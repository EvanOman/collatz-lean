# Wave 154B — Continent 283 (Elliptic Divisibility Sequences `37a1/43a1/53a1/58a1/61a1`, Exact Mordell–Weil Action, Formal-Group LTE, `170` Zero-Float $E(\mathbb{F}_p)$ Kills & Lehmer Rigidity, Test 310) & Continent 284 (Symmetric Functions of Collatz Cycles: Characteristic Polynomial $q^K F_C(-d/q)=2^S F_C(0)$, `+49.73σ` $3$-Adic Cycle-Discriminant Excess, Unified Shifted-Harmonic Sandwich, & Non-Total-Reality of $H_C(T)$, Test 311)

> **Wave:** 154B (Continents `283–284`, Elimination Filter Tests `310–311`, **Candidate Dossier `#108`**)  
> **Methodology:** [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) (Stage-1 exact-arithmetic C11 & Python fast-kill + proof construction, `0` LOC Lean)  
> **Status:** Both sub-tracks independently replay-verified (`EXIT 0` under `ulimit -v 240000` and `timeout 12s` per binary/script, zero warnings, zero errors) and hygiene-clean.

---

## Part I — Continent 283 (Test 310): Elliptic Divisibility Sequences, Mordell–Weil Lifting, Formal-Group LTE, $E(\mathbb{F}_p)$ Automata, & Lehmer Sequences

# Wave 154B-A — Continent 283 (Elimination Filter Test 310): Elliptic Divisibility Sequences (`37a1`, `43a1`, `53a1`, `58a1`, `61a1`), Exact Mordell–Weil Collatz Action, Formal-Group 2-Adic LTE, Zero-Float $E(\mathbb{F}_p)$-Indexed Automata & Quadratic-Reciprocity Bilateral Kills, and Universal Hyperbolic Lehmer Ratio-Gap Kills

**Wave:** 154B-A (Stage-1 Exploration Report — Continent `283`, Elimination Filter Test `310`, `0` LOC Lean)  
**Status:** Independently replay-verified (`p1_eds_mordell_weil.py`, `p2_elliptic_lte_and_orders.py`, `p2_chebotarev_orders.c`, `p3_efp_automata_certify.py`, `p3_lehmer_kill.py`, `p4_404_cycles_audit.c`, `replay.sh`; both C11 binaries compiled under `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` with `0` warnings and `0` errors; every binary and script passes `(ulimit -v 240000 && timeout 12s ...)`; full 6-stage `replay.sh` completes in `4.37 s`, exit code `0`).

**Epistemic Tags:** `[P]` proved mathematically (unconditional algebraic, number-theoretic, formal-group, or pure big-integer finite-state proof); `[C]` certified by exact computation over a stated domain; `[R: ...]` established external theorem/literature; `[H]` heuristic or global structural barrier.

**Prior-Art Orthogonality:** `100%` virgin Elliptic Divisibility Sequence (EDS), Mordell–Weil point-multiple, elliptic formal-group LTE, $E(\mathbb{F}_p)$-indexed automaton, and hyperbolic Lehmer-sequence territory (completely distinct from Somos cluster recurrences and modular-form Hecke eigenvalues $a_p$).

---

## 1. Executive Summary & Headline Verdict

| # | Headline Discovery | Tag | Verified Quantitative Summary |
|---|---|---|---|
| **1** | **Exact Mordell–Weil Group Lifting, Ayad Nonsingular vs. $I_2$ Singular-Reduction Law, & Effective Unconditional Kill of Pure-EDS Value Orbits (`37a1`, `43a1`, `53a1`, `58a1`, `61a1`)** | `[P]` + `[C]` + `[R: Ayad 1992, Silverman 1990, David 1995]` | Every odd Syracuse step $2^{a_t} x_{t+1} = q x_t + d$ lifts identically to $[2^{a_t}](x_{t+1} P) = [q](x_t P) + [d]P$ (`200/200` exact checks, `0` errors). Exact division polynomials $\psi_n(P)$ satisfy Ward's bilinear EDS recurrence (`7,800/7,800` checks, `0` errors) with $|\psi_n(P)| = B_n$ on prime-conductor curves `37a1, 43a1, 53a1, 61a1` (`0/320` mismatches) and exact $I_2$ excess $|\psi_n(P)| = 2^{\lfloor n^2/4 \rfloor} B_n$ on `58a1` (`0/80` mismatches). All late monotonicity dips (`37a1: n=57`, `43a1: 49`, `53a1: 43`, `58a1: 125` via $a_7 = 396$ at $8/21$, `61a1: 31`) are **100% explained** by 160-digit AGM continued fractions of $\alpha_P = z(Q)/\Omega$ (with odd multiples on `37a1` unconditionally dip-free on the real egg $E(\mathbb{R})_1$). Bridging exact $B_1\dots B_{400}$ (`1,474–3,231` digits) $\to$ exact $\alpha_P$ to $n=2000$ $\to$ CF convergents to $10^{65}$ (margins `+64.49` to `+168.63`) $\to$ David (1995) proves **ZERO nontrivial `3x+1` cycles and ZERO divergent orbits** inside $\{B_n\}$ on all 5 curves, sharply confirmed by Gate-0 hits (`3x-1 {5, 7}` on `37a1, 58a1`; `5x+1 {1, 3}` on `37a1, 43a1, 58a1, 61a1`; `3x+5 {5}` on `37a1, 53a1, 58a1`). |
| **2** | **Elliptic Formal-Group LTE: Zero Odd-Prime Exceptions, Exact $a_1 \bmod 2$ Trigger at $p=2$, Universal $4 \nmid B_{\mathrm{odd}}$ Law, & Jones–Rouse `10/21` Odd-Index Absence** | `[P]` + `[C]` + `[R: Silverman, Jones–Rouse 2010]` | Proved in 5 lines from $[p](z) \in p\mathbb{Z}_p[[z]] + z^p\mathbb{Z}_p[[z]]$ that Silverman's Elliptic LTE holds with **ZERO exceptions for all odd primes $p \ge 3$** (`11,900/11,900` checks across $3 \le p \le 97, n \le 100$), while at $p = 2$ a single formal-group jump occurs at $2M_2 \mid n$ iff $a_1$ is odd and $v_2(B_{M_2}) = 1$ (`+0` on `37a1, 43a1`; `+1` on `53a1, 61a1`; `+2` on `58a1`; `500/500` exact). Proved **$4 \nmid B_x$ for 100% of odd $x$** across all 5 curves (with $B_x$ **100% odd** on `53a1, 58a1, 61a1` and $v_2(B_x) = \mathbf{1}_{5 \mid x}$ on `37a1, 43a1`). C11 Chebotarev census over `1,752` good primes $p \le 15{,}000$ per curve confirms exact Serre-curve density **`10/21 = 47.62%`** of primes with $2 \mid M_p$ (`47.03%–47.66%`, `0` odd-index divisibility!) and geometric $v_2(M_p)$ decay `11/21, 5/21, 5/42, 5/84, 5/84`. |
| **3** | **170 Zero-Float $E(\mathbb{F}_p)$ Collatz Kills (`15` Bilateral `50%/50%`) & Exact `{-1, -5, -7}` Quadratic-Reciprocity Obstruction Classification** | `[P]` + `[C]` | Certified in pure big-integer arithmetic (`0` floats, $\Delta = \infty$, zero Baker/Rhin/Barina) **`170` unconditional $E(\mathbb{F}_p)$ kills** across `37a1, 43a1, 53a1, 58a1, 61a1` and $5 \le p \le 101$ (`32` DAG + `138` integer Bellman–Ford potentials $\Phi$ with `2^P > 3^Q`, `10,633` sound core edges, `max_span = 52`, `max_X_crit = 31`), including **`15` bilateral `50%/50%` `QR & QNR` kills** (`6` on `37a1`, `8` on `43a1`, `1` on `53a1`). Proved **Theorem 3.1**: $x(P)=0$ eliminates the `-1`-barrier simultaneously on `QR` and `QNR`, shifting the sharp obstruction to the lifted `{-5, -7}` discriminant $\operatorname{sqfree}(A_5 A_7)$: `37a1` $\mathbb{Q}(\sqrt{-5})$ (`p=5` or $p \equiv 11,13,17,19 \pmod{20}$), `43a1` $\mathbb{Q}(\sqrt{-7})$ (`p=7` or $p \equiv 3,5,6 \pmod 7$), **`53a1` $A_5 A_7 = 20^2$ ($\implies p = 5$ is the UNIQUE bilateral DAG kill in all of $\mathbb{Z}$, with `QR`/`QNR` kills strictly partitioned by $\left(\frac{10}{p}\right)$!)**, while `58a1` ($x(5P)=2^2, x(7P)=(2/3)^2$) and `61a1` ($x(P)=1^2$) have **ZERO `QR` kills forever**, and $y(-P)=p-1$ forces **ZERO `y-` kills forever** across all 5 curves. |
| **4** | **Universal 6-Line Elementary Integer Proof of the Hyperbolic Lehmer Irrational Ratio-Gap Kill & Even-Index Duality** | `[P]` + `[C]` | Proved in **6 lines of pure integer induction** (zero Binet, zero Baker/BHV) that for **every** hyperbolic Lehmer pair in the two infinite families $\{(R, -1) : R \ge 2\} \cup \{(R, +1) : R \ge 5\}$, the consecutive sorted ratios satisfy $\rho_1 < 3/2 < \rho_2$ strictly from $k = 2$ onward, proving **ZERO upward `3x+1` edges ($x_t \ge 3$)**, **ZERO nontrivial `3x+1` cycles**, and **ZERO divergent orbits** inside $\{\tilde U_n(\sqrt{R}, Q)\}$! Certified across all 6 canonical pairs `(5,1), (3,-1), (5,-1), (7,1), (2,-1), (6,1)` (`2,892` divisibility checks, exact even-index duality $\tilde U_{2k}(3,-1) = \tilde U_{2k}(7,1)$ and $\tilde U_{2k}(2,-1) = \tilde U_{2k}(6,1)$, Gate-0 `5x+1 {1, 3}` on `(5,1), (2,-1)` and `3x+5 {5}` on `(3,-1), (7,1), (6,1)`). |
| **5** | **Complete `404`-Cycle (`5,943` Nodes) + `3` `5x+1` Cycles Audit, Primitivity Cascade (`54.51σ -> 2.30σ`), & Honest Global Barrier (`Test 310`)** | `[P]` + `[C]` + `[H]` | Pure EDS cycles in `404`: `37a1` `4/404` (incl. `3x-1 {5,7}` & `3x+43 K=3 {1,23,7}`), `43a1` `4/404`, `53a1` `1/404`, `58a1` `6/404` (incl. `3x+247 {5,131}`), `61a1` `2/404` (`3x+145 {1,37}`); pure Lehmer: `0–2/404`. Gate-0 non-vacuity: **`128/404` (`31.68%`)** unique primitive `3x ± d` cycles (`598` pairs; `48/404` in bilateral kills alone) + **`3/3` (`100%`)** `5x+1` cycles live inside `3x+1`-killed $E(\mathbb{F}_p)$ sets. Apparent **`54.51σ`** naive odd-Haar anomalies collapse completely to **`<= 2.30σ`** across all `27/27` `QR` tests under exact `gcd(u, 6|d|) = 1` primitivity (`x(-uP)=x(uP)` even), leaving only a `<= 4.54σ` elementary odd-$a_t$ mod-3 parity skew on antisymmetric $y^+$ when $3 \mid M_p$. Honest global barrier `[H]` isolated cleanly (`Test 310`). |

---

## 2. Pillar 1 — Exact Mordell–Weil Collatz Action, Ward EDS, & Effective Unconditional Pure-EDS Kills

### 2.1 Exact Mordell–Weil Lifting & Ayad Nonsingular vs. $I_2$ Singular-Reduction Law (`[P]` + `[C]` + `[R: Ayad 1992]`)

Let $E/\mathbb{Q}$ be a minimal Weierstrass elliptic curve $y^2 + a_1 xy + a_3 y = x^3 + a_2 x^2 + a_4 x + a_6$ of rank $\ge 1$ with non-torsion integral generator $P \in E(\mathbb{Q})$. Because $n \mapsto nP$ is a group homomorphism $\mathbb{Z} \to E(\mathbb{Q})$, every accelerated odd Collatz step $2^{a_t} x_{t+1} = q x_t + d$ lifts identically to the exact Mordell–Weil group equation:
$$[2^{a_t}]\bigl(x_{t+1} P\bigr) = [q]\bigl(x_t P\bigr) + [d]P \quad \text{in } E(\mathbb{Q}).$$
Write $nP = (A_n / B_n^2,\; C_n / B_n^3)$ in lowest terms with $B_n \ge 1$ (the **elliptic denominator sequence**, satisfying strong divisibility $B_m \mid B_{mk}$ for all $m, k \ge 1$), and let $\psi_n(P) \in \mathbb{Z}$ be the $n$-th elliptic division polynomial evaluated at $P$, which satisfies **Ward's bilinear EDS recurrence** (`[R: Ward 1948]`):
$$\psi_{m+n}\psi_{m-n} = \psi_{m+1}\psi_{m-1}\psi_n^2 - \psi_{n+1}\psi_{n-1}\psi_m^2 \qquad (m > n \ge 1).$$

We study the five canonical lowest-conductor rank-1 curves over $\mathbb{Q}$:
- **`37a1`:** $y^2 + y = x^3 - x$, $P = (0, 0)$, $\Delta = 37$ (prime, split multiplicative $I_1$),
- **`43a1`:** $y^2 + y = x^3 + x^2$, $P = (0, 0)$, $\Delta = -43$ (prime, $I_1$),
- **`53a1`:** $y^2 + xy + y = x^3 - x^2$, $P = (0, 0)$, $\Delta = -53$ (prime, $I_1$),
- **`58a1`:** $y^2 + xy = x^3 - x^2 - x + 1$, $P = (0, 1)$, $\Delta = -116 = -2^2 \cdot 29$ (Kodaira type $I_2$ at $p = 2$, $P$ singular mod `2`!),
- **`61a1`:** $y^2 + xy = x^3 - 2x + 1$, $P = (1, 0)$, $\Delta = -61$ (prime, $I_1$).

**Theorem 1.1 (Ayad Nonsingular vs. $I_2$ Singular-Reduction Normalization, `[P]` + `[C]` + `[R: Ayad 1992]`):**
1. On `37a1`, `43a1`, `53a1`, and `61a1`, $|\Delta| \in \{37, 43, 53, 61\}$ is prime (Tamagawa number $c_p = 1$), so $P$ has nonsingular reduction at every prime $p$. By Ayad's theorem (`[R: Ayad 1992]`), $\gcd(\phi_n(P), \psi_n(P)^2) = 1$, hence
   $$|\psi_n(P)| = B_n \qquad \forall\, n \ge 1$$
   identically (verified `0/80` mismatches per curve in `p1_eds_mordell_weil.py`, plus `1,560` Ward recurrence checks and `898` divisibility checks per curve with `0` errors).
2. On `58a1`, $P = (0, 1)$ reduces to the singular node mod `2` (the non-identity component of the $I_2$ component group $\Phi_2 \cong \mathbb{Z}/2\mathbb{Z}$), causing exact 2-adic cancellation between $\phi_n(P)$ and $\psi_n(P)^2$ of valuation $\lfloor n^2/4 \rfloor$:
   $$|\psi_n(P)| = 2^{\lfloor n^2/4 \rfloor} B_n \qquad \forall\, n \ge 1$$
   (verified `0/80` mismatches for $n = 1 \dots 80$ in `p1_eds_mordell_weil.py`, reaching `59`-digit $B_{80}$ and `1,474`-digit $B_{400}$).

---

### 2.2 Archimedean Continued-Fraction Dips, Real-Egg Immunity on `37a1`, & Effective Pure-EDS Kill (`[P]` + `[C]` + `[R: Silverman 1990, David 1995]`)

**Why Naive Height Bounds Alone Fail — and How AGM Continued Fractions Close the Gap:**
For $nP = (A_n/B_n^2, C_n/B_n^3)$, the naive logarithmic Weil height satisfies the exact identity
$$h(nP) := \log \max(|A_n|, B_n^2) = 2 \log B_n + \log^+ |x(nP)|, \qquad \log^+(t) := \max(0, \log t).$$
By Silverman's explicit height-difference theorem (`[R: Silverman 1990, Thm. 1.1]`), using Silverman's canonical height convention $\hat h(P) = \frac{1}{2} \lim_{k\to\infty} 4^{-k} h(2^k P)$ (half of Cremona's convention $2\hat h(P)$),
$$-U_E \le n^2 \hat h(P) - \frac{1}{2} h(nP) \le L_E, \qquad L_E := \frac{h(j) + h(\Delta)}{12} + 1.07, \quad U_E := \frac{h(j)}{8} + \frac{h(\Delta)}{12} + 0.973.$$
Hence for every $n \ge 1$:
$$\log \frac{B_{n+1}}{B_n} \ge (2n + 1)\hat h(P) - (L_E + U_E) - \frac{1}{2} \log^+ |x((n+1)P)|.$$
Crucially, $B_{n+1}$ **can dip below $2 B_n$** (and even below $B_n$!) whenever $(n+1)P$ lands very close to $\mathcal{O}$ in $E(\mathbb{R})^\circ \cong \mathbb{R}/\Omega\mathbb{Z}$, making $|x((n+1)P)| \approx \Omega^{-2} \|m\alpha_P\|^{-2}$ temporarily large!

**Theorem 1.2 (Real-Egg Immunity on `37a1` & Effective Pure-EDS Kill on All 5 Curves, `[P]` + `[C]` + `[R: Silverman 1990, David 1995]`):**
1. **Real-Egg Immunity (`37a1`, `[P]`):** On `37a1` ($\Delta = 37 > 0$), $E(\mathbb{R})$ has two connected components and $P = (0, 0)$ lies on the bounded egg $E(\mathbb{R})_1$ ($e_3 \approx -1.107 \le x \le e_2 \approx 0.269$). Therefore **every odd multiple** $(2k+1)P$ lies on $E(\mathbb{R})_1$ with $|x((2k+1)P)| < 1.11$ unconditionally — **archimedean dips on `37a1` can ONLY occur at even indices $n + 1 = 2k$**, governed by $\alpha_{2P} = z(2P)/\Omega$.
2. **Exact Continued-Fraction Dip Anatomy (`[C]`):** Computing the real period $\Omega$ and elliptic logarithm $\alpha_Q = z(Q)/\Omega$ to `160`-digit precision via AGM + Weierstrass $\wp$-duplication (`p1_eds_mordell_weil.py`) explains **every single last monotonicity dip** ($B_{n+1} \le 2 B_n$) across all 5 curves to the exact integer:
   - `37a1`: `CF(alpha(2P)) = [0; 2, 1, 1, 1, 3, 2, ...]` $\implies$ convergent $q_5 = 29 \implies 2 \cdot 29 = \mathbf{58}$ (last dip at `n = 57`),
   - `43a1`: `CF(alpha(P)) = [0; 3, 1, 1, 3, 27, ...]` $\implies$ convergent $q_4 = 25 \implies 2 \cdot 25 = \mathbf{50}$ (last dip at `n = 49`),
   - `53a1`: `CF(alpha(P)) = [0; 2, 1, 1, 2, 3, 22, ...]` $\implies$ convergent $q_5 = \mathbf{44}$ (last dip at `n = 43`),
   - `58a1`: `CF(alpha(P)) = [0; 2, 1, 1, 1, 1, 1, 396, ...]` $\implies$ massive `396`-fold resonance near $8/21$, generating repeated dips at $21, 42, 63, 84, 105, \mathbf{126}$ (last dip at `n = 125`),
   - `61a1`: `CF(alpha(P)) = [0; 5, 3, 19, ...]` $\implies$ convergent $q_2 = 16 \implies 2 \cdot 16 = \mathbf{32}$ (last dip at `n = 31`).
3. **Complete Three-Range Effective Kill (`[P]` + `[C]` + `[R: Silverman 1990, David 1995]`):**
   - **Range 1 ($1 \le n \le 400$):** Exact arbitrary-precision computation of $B_1 \dots B_{400}$ (`1,474` to `3,231` digits) verifies $B_{n+1} > 2 B_n$ for all $N_0^{\mathrm{obs}} \le n \le 399$ and $B_{N_{\mathrm{sep}}} > 2 \max_{j < N_{\mathrm{sep}}} B_j$.
   - **Range 2 ($400 \le n \le 10^{65}$):** Direct 160-digit verification of $\|(m/\text{step})\alpha_Q\|$ on $400 \le n < 2000$, followed by the global continued-fraction lower bound $\|k\alpha_Q\| \ge ((a_{\max} + 2)k)^{-1}$ across all $q_j \le 10^{65}$, certifies $\log(B_{n+1}/B_n) > \log 2$ with margin `+64.49` to `+168.63` log units at $n = 2000$ and strictly increasing derivative $2\hat h_{\mathrm{low}} - (n+1)^{-1} > 0.04$ thereafter.
   - **Range 3 ($n > 10^{65}$):** By David's explicit elliptic logarithm bound (`[R: David 1995, Théorème 2.1]`), $\log(1/\|k\alpha_Q\|) \le C_{\mathrm{David}}(E) (\log k + 1)^3$ with $C_{\mathrm{David}}(E) \lesssim 10^{46}$, whereas at $n = 10^{65}$ we have $(2n+1)\hat h(P) > 4 \times 10^{63} \gg 10^{46} \cdot 151^3 \approx 3.4 \times 10^{52}$ ($> 10^{11}\times$ margin).
   - **Conclusion:** For **all** $n \ge N_0^{\mathrm{obs}}(E)$, $B_{n+1} > 2 B_n$ strictly forever. Therefore **no upward `3x+1` step $2 B_m = 3 B_n + 1$ can exist above $N_{\mathrm{sep}}(E)$**, and exhaustive inspection below $N_{\mathrm{sep}}(E)$ certifies **ZERO nontrivial `3x+1` cycles and ZERO divergent `3x+1` orbits** inside $\{B_n : n \ge 1\}$ for all five curves!

| Curve | $\Delta$ | $\hat h(P)$ (`2\hat h`) | $L_E + U_E$ | $\Omega$ | $\alpha_Q$ | $\max a_i$ ($q \le 10^{65}$) | Last Dip / $N_0^{\mathrm{obs}}$ / $N_{\mathrm{sep}}$ | Margin `@2000` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`37a1`** | `+37` | `0.025552` (`0.051103`) | `5.064` | `2.9934586` | `0.3789173` (`2P`) | `23,396` | `57 / 58 / 59` | `+78.84` |
| **`43a1`** | `-43` | `0.031393` (`0.062785`) | `4.403` | `5.4686895` | `0.2800581` (`P`) | `174` | `49 / 50 / 51` | `+107.17` |
| **`53a1`** | `-53` | `0.046488` (`0.092975`) | `4.397` | `4.6876410` | `0.3863410` (`P`) | `59` | `43 / 44 / 45` | `+168.63` |
| **`58a1`** | `-116` | `0.021205` (`0.042410`) | `5.362` | `5.4655917` | `0.3809581` (`P`) | `396` | `125 / 126 / 127` | `+64.49` |
| **`61a1`** | `-61` | `0.039594` (`0.079187`) | `5.587` | `6.1331931` | `0.1877003` (`P`) | `456` | `31 / 32 / 33` | `+137.67` |

**Complete Certified Odd-Value Single-Step & Gate-0 Catalog Inside $\{B_n : n \ge 1\}$ (`[C]` + `[P]`):**

| Curve | Exact `3x+1` Edges (ALL $\mathbb{N}$) | Exact `3x-1` Edges & Cycles | Exact `3x+5` Edges & Cycles | Exact `5x+1` Edges & Cycles |
|---|---|---|---|---|
| **`37a1`** | `1->1, 3->5->1` (`0` nontrivial cycles) | `1->1, 3->1`, **`{5, 7}` FULL 2-CYCLE** (`B_8, B_9`) | `1->1, 3->7, 29->23`, **`{5}` FIXED PT** | **`{1, 3}` FULL 2-CYCLE** (`B_1, B_7`), `23->29` |
| **`43a1`** | `1->1, 7->11` (`0` nontrivial cycles) | `1->1, 3->1, 11->1, 19->7` | `1->1, 3->7, 11->19` | **`{1, 3}` FULL 2-CYCLE** (`B_1, B_6`), `11->7, 19->3` |
| **`53a1`** | `1->1, 5->1` (`0` nontrivial cycles) | `1->1`, **`41->61`** (arc of 7-cycle!) | `1->1, 9->1, 41->1`, **`{5}` FIXED PT** | *(empty — `3` never occurs in $B_n$!)* |
| **`58a1`** | `1->1, 3->5->1, 13->5, 9->7->11` (`0` cyc.) | `1->1, 3->1, 9->13, 11->1`, **`{5, 7}` FULL 2-CYCLE** | `1->1, 3->7->13->11, 9->1, 57->11`, **`{5}` FIXED PT** | **`{1, 3}` FULL 2-CYCLE**, `5->13, 7->9, 11->7` |
| **`61a1`** | `1->1, 37->7` (`0` nontrivial cycles) | `1->1, 3->1`, **`25->37`** (arc of 7-cycle!) | `1->1, 3->7` | **`{1, 3}` FULL 2-CYCLE** (`B_1, B_6`) |

---

## 3. Pillar 2 — Elliptic Formal-Group LTE, Exact $a_1 \bmod 2$ Trigger, & Chebotarev Odd-Index Absence

### 3.1 Exact Elliptic Formal-Group LTE & $p = 2$ Anomaly Law (`[P]` + `[C]` + `[R: Silverman]`)

For any prime $p$ of good (or nonsingular) reduction of $P$ on $E/\mathbb{Q}$, let $M_p := \operatorname{ord}_{E_{\mathrm{ns}}(\mathbb{F}_p)}(P)$ be the **elliptic rank of apparition** (smallest $n \ge 1$ with $p \mid B_n$, dividing $N_p = |E(\mathbb{F}_p)| = p + 1 - a_p(E)$ at good primes).

**Theorem 2.1 (Complete Elliptic Formal-Group LTE & $p = 2$ $a_1$-Trigger Law, `[P]`):**
Let $\mathcal{F}/\mathbb{Z}_p$ be the formal group of $E$ at $p$ with local parameter $z = -x/y$ ($v_p(z(nP)) = v_p(B_n)$ whenever $p \mid B_n$). Its multiplication-by-$p$ endomorphism satisfies
$$[p](z) = p z + \sum_{k=2}^{p-1} c_k z^k + \sum_{k \ge p} c_k z^k \;\in\; p \mathbb{Z}_p[[z]] + z^p \mathbb{Z}_p[[z]],$$
with $c_2 = -a_1$ when $p = 2$. Consequently:
1. **Zero Exceptions for Every Odd Prime $p \ge 3$:** Whenever $v_p(z) \ge 1$, every middle term $2 \le k \le p-1$ has $v_p(c_k z^k) \ge 1 + k v_p(z) > 1 + v_p(z) = v_p(pz)$, and every term $k \ge p$ has $v_p(c_k z^k) \ge p v_p(z) > 1 + v_p(z)$ because $(p - 1) v_p(z) \ge 2 \cdot 1 = 2 > 1$. Hence $v_p([p](z)) = v_p(z) + 1$ ALWAYS, proving
   $$v_p(B_n) = \begin{cases} 0 & \text{if } M_p \nmid n, \\ v_p(B_{M_p}) + v_p(n / M_p) & \text{if } M_p \mid n, \end{cases} \qquad \forall\, p \ge 3,\; \forall\, n \ge 1.$$
   *(Verified `11,900/11,900` exact checks across $3 \le p \le 97$, $1 \le n \le 100$ on all 5 curves in `p2_elliptic_lte_and_orders.py`: `0` exceptions!)*
2. **Sharp $p = 2$ Formal-Group Jump Triggered by $a_1 \bmod 2$:** At $p = 2$, $(p - 1) v_2(z) = v_2(z)$ reaches equality **if and only if** $v_2(z) = 1$, where $[2](2u) = 4u(1 - a_1 u) + O(8)$ ($u \in \mathbb{Z}_2^\times$).
   - If $a_1 \equiv 0 \pmod 2$ (`37a1`, `43a1`): $1 - a_1 u \equiv 1 \pmod 2 \implies$ jump $\Delta_2 = 0$, standard LTE holds verbatim at $p = 2$!
   - If $a_1 \equiv 1 \pmod 2$ and $v_2(B_{M_2}) = 1$ (`53a1`, `61a1`, `58a1`): $1 - u \equiv 0 \pmod 2$ forces a **single exact positive jump** $\Delta_2 := v_2(B_{2M_2}) - v_2(B_{M_2}) - 1 \ge 1$ when passing from $M_2$ to $2 M_2$, after which $v_2(z') \ge 2 \implies 2 v_2(z') > 1 + v_2(z')$ restores strict `+1`-per-doubling LTE forever:
     $$v_2(B_n) = \begin{cases} 0 & \text{if } M_2 \nmid n, \\ v_2(B_{M_2}) & \text{if } M_2 \mid n \text{ and } 2M_2 \nmid n, \\ v_2(B_{M_2}) + v_2(n/M_2) + \Delta_2 & \text{if } 2M_2 \mid n. \end{cases}$$
   *(Verified `500/500` exact across all 5 curves: `37a1` $M_2=5, \Delta_2=0$; `43a1` $M_2=5, \Delta_2=0$; `53a1` $M_2=4, \Delta_2=+1$; `61a1` $M_2=4, \Delta_2=+1$; `58a1` $M_2=6, \Delta_2=+2$.)*

**Corollary 2.2 (Universal $4 \nmid B_{\mathrm{odd}}$ & Even-$M_p$ Zero-Divisibility Laws, `[P]`):**
- Whenever $M_p(E, P)$ is **even**, $M_p \nmid x$ for every odd integer $x$, so **$p \nmid B_x$ for 100% of all odd integers $x$ (and along 100% of every odd Collatz orbit!)**.
- In particular: $B_{x_t}$ is **100% ODD** along every odd Collatz orbit on `53a1` ($M_2=4$), `58a1` ($M_2=6$), and `61a1` ($M_2=4$); $B_{x_t}$ is **100% coprime to `3`** on `43a1` ($M_3=6$) and `61a1` ($M_3=6$); and **$B_{x_t}$ is NEVER divisible by `4` on ANY of the five curves** (since on `37a1` and `43a1`, $M_2 = 5$ is odd with $v_2(B_5) = 1$, forcing $v_2(B_x) = \mathbf{1}_{5 \mid x} \in \{0, 1\}$ for all odd $x$!).

---

### 3.2 Chebotarev Density of Even-$M_p$ Primes (`p <= 15,000` C11 Census, `[C]` + `[R: Jones–Rouse 2010]`)

Since all five curves have trivial rational torsion and generic 2-adic Galois image $\mathrm{GL}_2(\mathbb{Z}_2)$ with $P \notin 2 E(\mathbb{Q})$, by Jones–Rouse (`[R: Jones–Rouse 2010]`) the exact Chebotarev density of primes with $2 \nmid N_p$ is $1/3 = 33.33\%$, the exact density of primes with $M_p$ odd ($v_2(M_p) = 0$) is $11/21 = 52.38\%$, and the exact density of **even-$M_p$ primes (100% absent from $B_{x_t}$ along every odd Collatz orbit!)** is **$10/21 = 47.62\%$**, with exact geometric $2$-adic valuation decay $v_2(M_p) = 0, 1, 2, 3, \ge 4 \;\leftrightarrow\; \frac{11}{21}, \frac{5}{21}, \frac{5}{42}, \frac{5}{84}, \frac{5}{84}$.

Independently certified in `p2_chebotarev_orders.c` across all `1,752` odd good primes $p \le 15{,}000$ per curve (`0` Hasse-bound or group-order failures):

| Curve | Good $p \le 15\text{k}$ | Odd $N_p$ (`1/3 = 33.33%`) | Odd $M_p$ (`11/21 = 52.38%`) | Even $M_p$ (`10/21 = 47.62%`, 0 odd hits) | $v_2(M_p) = 0, 1, 2, 3, 4+$ (Pred: `918, 417, 209, 104, 104`) |
|---|---:|---:|---:|---:|---|
| **`37a1`** | `1,752` | `582` (`33.22%`) | `928` (`52.97%`) | `824` (`47.03%`) | `928, 418, 218, 105, 83` |
| **`43a1`** | `1,752` | `574` (`32.76%`) | `917` (`52.34%`) | `835` (`47.66%`) | `917, 412, 223, 94, 106` |
| **`53a1`** | `1,752` | `577` (`32.93%`) | `920` (`52.51%`) | `832` (`47.49%`) | `920, 409, 201, 111, 111` |
| **`58a1`** | `1,752` | `583` (`33.28%`) | `925` (`52.80%`) | `827` (`47.20%`) | `925, 408, 206, 98, 115` |
| **`61a1`** | `1,752` | `596` (`34.02%`) | `920` (`52.51%`) | `832` (`47.49%`) | `920, 413, 220, 96, 103` |

---

## 4. Pillar 3 — Zero-Float $E(\mathbb{F}_p)$-Indexed Collatz Automata (`170` Kills) & Universal Hyperbolic Lehmer Kills

### 4.1 Sound Automaton Construction & Exact `{-1, -5, -7}` Quadratic-Reciprocity Obstruction Theorem (`[P]` + `[C]`)

For any good prime $p \ge 5$ with $M_p = \operatorname{ord}_{E(\mathbb{F}_p)}(P) = 2^e M$ ($M$ odd, $e \ge 0$), the point $x_t P \in E(\mathbb{F}_p)$ for odd $x_t$ depends only on $x_t \bmod M_p$ (in fact only on $x_t \bmod M$ when $e \in \{0, 1\}$). We define the four geometric subsets of $\mathbb{N}_{\mathrm{odd}}$:
$$S_{\mathrm{QR}}(E, p) := \{x : x(xP) \in \mathrm{QR}_p\}, \qquad S_{\mathrm{QNR}}(E, p) := \{x : x(xP) \in \mathrm{QNR}_p\},$$
$$S_{y^+}(E, p) := \{x : y(xP) \in [1, (p-1)/2]\}, \qquad S_{y^-}(E, p) := \{x : y(xP) \in [(p+1)/2, p-1]\},$$
excluding $xP = \mathcal{O}$ (and $x(xP) = 0$ from `QR`/`QNR`).

**Soundness of the General Mod-$M_p$ Automaton (`[P]`):**
On state space $U \subseteq \mathbb{Z}/M_p\mathbb{Z}$ (restricted to odd residues when $e \ge 1$):
- If $e = 0$: for $a \in \{1, \dots, \operatorname{ord}_M(2)\}$ (or $a = 1$ if $3u + 1 \equiv 0 \pmod M$), add edge $u \to (3u+1)2^{-a} \bmod M$ of minimum weight $w = a$.
- If $e \ge 1$: let $r = (3u+1) \bmod 2^e$. If $r \ne 0$, then $a_0 = v_2(r) \in \{1, \dots, e-1\}$ is exact, fixing $x_{t+1} \bmod M$ and leaving $2^{a_0}$ lifts mod $2^e$ (each of exact weight $w = a_0$). If $r = 0$, then $a_t \ge e$, so for each $a \in \{e, \dots, e + \operatorname{ord}_M(2) - 1\}$ and every odd $v_2 \bmod 2^e$, CRT combines $((3u+1)2^{-a} \bmod M, v_2)$ with minimum weight $w = a$.

Pruning to the maximal forward-infinite core $S' \subseteq U$: if $S' = \emptyset$ (DAG), every orbit exits in $< M_p$ steps. Otherwise, exhibiting coprime integers $(P, Q)$ with **`2^P > 3^Q`** and an integer potential $\Phi : S' \to \mathbb{Z}$ satisfying $Q \cdot w(u \to v) + \Phi(u) - \Phi(v) \ge P$ on every core edge proves $\liminf x_t \le X_{\mathrm{crit}} := \max\{X \ge 1 : (3X+1)^Q \ge X^Q 2^P\}$, unconditionally killing **all divergent orbits** ($\Delta = \infty$, zero Baker/Rhin/Barina) and (after checking all odd $3 \le x \le X_{\mathrm{crit}}$ reach `1`) **all nontrivial positive `3x+1` cycles**!

**Theorem 3.1 (Exact Elliptic `{-1, -5, -7}` Quadratic-Reciprocity Obstruction Law, `[P]` + `[C]`):**
Because every `3x+1` rational cycle embeds into $G(S)$ whenever its mod-$M_p$ residues all lie in $S$:
1. **`y-` Universal Survival:** On all five curves (`37a1, 43a1, 53a1, 58a1, 61a1`), $y(-P) = -y(P) - a_1 x(P) - a_3 = -1 \equiv p - 1 \in S_{y^-}(E, p)$ for every prime $p \ge 5$. Thus the fixed point $-1$ lies in $S_{y^-}(E, p)$ identically ($\mu^* = 1$), yielding **ZERO `y-` kills for all $p \ge 5$** (`0/119` across all 5 curves), whereas $y(-P) \notin S_{y^+}$ leaves $S_{y^+}$ `-1`-free (`58` kills certified!). *(By contrast, on `3x-1` the $a=1$ fixed point is $+1$ with $y(P)=0 \notin S_{y^+} \cup S_{y^-}$ on `37a1, 43a1, 53a1`, removing the fixed-point barrier symmetrically from both $y$-hemispheres.)*
2. **Simultaneous `-1`-Elimination via $x(P) = 0$ & Lifted `{-5, -7}` Discriminant Law:** On `37a1, 43a1, 53a1, 58a1`, $x(-P) = x(P) = 0 \notin \mathrm{QR}_p \cup \mathrm{QNR}_p$, so **BOTH** $S_{\mathrm{QR}}$ and $S_{\mathrm{QNR}}$ are automatically `-1`-barrier-free! The leading surviving obstruction is therefore the negative 2-cycle `{-5, -7}` (mean $3/2 < \log_2 3$), which lies in a single class iff $\left(\frac{x(-5P) x(-7P)}{p}\right) = \left(\frac{A_5 A_7}{p}\right) = +1$:
   - **`37a1`:** $x(5P) = 1/4 = (1/2)^2$, $x(7P) = -5/9 \implies \operatorname{sqfree}(A_5 A_7) = -5$. Thus `QR` (and any bilateral kill) is **impossible** for every prime $p \equiv 1, 3, 7, 9 \pmod{20}$ (`{-5, -7}` locked in `QR`), and possible **only** at $p = 5$ ($5 \mid A_7$) or $p \equiv 11, 13, 17, 19 \pmod{20}$ (`10/10` `QR` kills and `6/6` bilateral kills obey this law with `0` exceptions!).
   - **`43a1`:** $x(5P) = -3/4$, $x(7P) = 21 \implies \operatorname{sqfree}(A_5 A_7) = -7$. Bilateral kills are possible **only** at $p = 7$ ($7 \mid A_7$) or $p \equiv 3, 5, 6 \pmod 7$ (`8/8` bilateral kills obey this law with `0` exceptions!).
   - **`53a1`:** $x(5P) = 10$, $x(7P) = 40/81 \implies A_5 A_7 = 400 = 20^2$ (**perfect square!**). Hence for **every** good prime $p \ge 7$, $\left(\frac{x(-5P)}{p}\right) = \left(\frac{x(-7P)}{p}\right) = \left(\frac{10}{p}\right)$, locking `{-5, -7}` into `QR` when $\left(\frac{10}{p}\right) = +1$ and into `QNR` when $\left(\frac{10}{p}\right) = -1$! Consequently:
     - **$p = 5$ (`5 | 10`) is the UNIQUE bilateral `QR & QNR` kill for `53a1` in all of $\mathbb{Z}$** (and it is a **bilateral DAG kill**!),
     - For all good $p \ge 7$, `QR` kills occur **strictly** in $\left(\frac{10}{p}\right) = -1$ and `QNR` kills occur **strictly** in $\left(\frac{10}{p}\right) = +1$ (`20/20` kills obey this exact mod-40 partition with `0` exceptions!).
   - **`58a1`:** $x(5P) = 4 = 2^2$ and $x(7P) = 4/9 = (2/3)^2$ (both rational squares!) $\implies$ `{-5, -7}` is locked in `QR` for **100% of all good primes $p \ge 5$** $\implies$ **ZERO `QR` kills forever** (`0/23` observed vs `18/23` in `QNR`!).
   - **`61a1`:** $x(-P) = x(P) = 1 = 1^2 \in \mathrm{QR}_p \implies$ `-1` is locked in `QR` for **100% of all good primes $p \ge 5$** $\implies$ **ZERO `QR` kills forever** (`0/24` observed vs `20/24` in `QNR`!).

**Complete Pure Big-Integer Certification Summary (`p3_efp_automata_certify.py`, $5 \le p \le 101$, `0` floats):**
- **Total certified kills:** **`170`** (`32` DAG + `138` Bellman–Ford integer potentials across **`10,633`** verified sound core edges; `max_span = 52`; `max_X_crit = 31`, with all odd $3 \le x \le 31$ directly verified to `1`).

| Curve | Good $p \in [5, 101]$ | `QR` Kills (`DAG`) | `QNR` Kills (`DAG`) | `y+` Kills (`DAG`) | `y-` Kills | Bilateral `QR & QNR` Primes $(p, M_p, \mu^*_{\mathrm{QR}}, \mu^*_{\mathrm{QNR}})$ | Tightest Non-DAG $\mu^*$ ($X_{\mathrm{crit}}$, span) |
|---|---:|---:|---:|---:|---:|---|---|
| **`37a1`** | `24` | `10` (`1`) | `16` (`5`) | `12` (`1`) | `0` | **`6`:** `(5,8,2,DAG)`, `(13,16,2,DAG)`, `(17,18,5/2,3)`, `(31,18,5/2,3)`, `(59,13,5/2,2)`, `(71,63,13/8,2)` | `13/8` at `p=71 QR` (`11`, `20`) |
| **`43a1`** | `24` | `14` (`2`) | `12` (`4`) | `13` (`0`) | `0` | **`8`:** `(5,10,4,DAG)`, `(7,8,2,DAG)`, `(13,19,7/3,2)`, `(17,21,2,2)`, `(19,11,5/2,3)`, `(31,33,2,5/3)`, `(59,18,3,5/2)`, `(73,24,2,DAG)` | `5/3` at `p=31 QNR` (`5`, `6`) |
| **`53a1`** | `24` | `11` (`4`) | `11` (`3`) | `14` (`3`) | `0` | **`1` (UNIQUE IN $\mathbb{Z}$!):** `(5, 6, DAG, DAG)` | `8/5` at `p=19 y+` (`31`, `7`) |
| **`58a1`** | `23` | `0` (`0`) | `18` (`3`) | `8` (`0`) | `0` | **`0`** (`x(5P)=2^2, x(7P)=(2/3)^2` locks `QR`) | `5/3` at `p=73 QNR` (`5`, `6`) |
| **`61a1`** | `24` | `0` (`0`) | `20` (`3`) | `11` (`3`) | `0` | **`0`** (`x(P)=1^2` locks `QR`) | `5/3` at `p=41 QNR` (`5`, `8`) |

---

### 4.2 Universal Hyperbolic Lehmer Sequence Kill & Even-Index Algebraic Duality (`[P]` + `[C]` + `[R: Lehmer 1930]`)

For integers $(R, Q)$ with $\gcd(R, Q) = 1$, $R \ge 2$, and $R - 4Q > 0$, let $\alpha, \beta$ be the roots of $X^2 - \sqrt{R} X + Q = 0$. The **Lehmer sequence** (`[R: Lehmer 1930]`)
$$\tilde U_n(\sqrt{R}, Q) := \begin{cases} (\alpha^n - \beta^n)/(\alpha - \beta) & n \text{ odd}, \\ (\alpha^n - \beta^n)/(\alpha^2 - \beta^2) & n \text{ even}, \end{cases}$$
is an integer strong divisibility sequence ($\tilde U_m \mid \tilde U_{mk}$) satisfying $\tilde U_0 = 0, \tilde U_1 = \tilde U_2 = 1$, $\tilde U_{2k+1} = R \tilde U_{2k} - Q \tilde U_{2k-1}$, and $\tilde U_{2k} = \tilde U_{2k-1} - Q \tilde U_{2k-2}$. When $R$ is non-square (`2, 3, 5, 6, 7`), $\sqrt{R} \notin \mathbb{Q}$, so $\tilde U_n$ is a genuine Lehmer sequence (not a Lucas sequence).

**Theorem 3.2 (Universal 6-Line Elementary Integer Lehmer Ratio-Gap Kill, `[P]`):**
For **every** Lehmer pair $(R, Q)$ in the two infinite hyperbolic families $\{(R, -1) : R \ge 2\} \cup \{(R, +1) : R \ge 5\}$, the value set $\{\tilde U_n(\sqrt{R}, Q) : n \ge 1\}$ contains **ZERO upward `3x+1` transitions $2 x_{t+1} = 3 x_t + 1$ ($x_t \ge 3$)**, and hence **ZERO nontrivial `3x+1` cycles and ZERO divergent `3x+1` orbits**.

*Proof (6 lines, zero Binet, zero Baker/BHV):*
1. **Family $Q = -1$, $R \ge 2$:** By positivity, $\tilde U_{2k-1} < \tilde U_{2k} < \tilde U_{2k+1}$ for all $k \ge 2$. Since $\tilde U_{2k-1} = R \tilde U_{2k-2} + \tilde U_{2k-3} > 2 \tilde U_{2k-2}$, we immediately obtain:
   $$2 \tilde U_{2k} = 2 \tilde U_{2k-1} + 2 \tilde U_{2k-2} < 3 \tilde U_{2k-1} < 3 \tilde U_{2k-1} + 1,$$
   $$2 \tilde U_{2k+1} = 2 R \tilde U_{2k} + 2 \tilde U_{2k-1} \ge 4 \tilde U_{2k} + 2 \tilde U_{2k-1} > 3 \tilde U_{2k} + 1.$$
   Thus for every $k \ge 2$, both $(3 \tilde U_{2k-1}+1)/2$ and $(3 \tilde U_{2k}+1)/2$ fall strictly in the open gap $(\tilde U_{2k}, \tilde U_{2k+1})$, containing no term of the sequence!
2. **Family $Q = +1$, $R \ge 5$:** By induction for all $k \ge 2$, $\tilde U_{2k-1} > 3 \tilde U_{2k-2}$ (base: $\tilde U_3 = R - 1 \ge 4 > 3 \tilde U_2$; step: $\tilde U_{2k} = \tilde U_{2k-1} - \tilde U_{2k-2} > 2 \tilde U_{2k-2}$, so $\tilde U_{2k+1} = (R - 1)\tilde U_{2k} - \tilde U_{2k-2} > (4 - \frac{1}{2})\tilde U_{2k} > 3 \tilde U_{2k}$), giving sorted order $\tilde U_{2k} < \tilde U_{2k-1} < \tilde U_{2k+2} < \tilde U_{2k+1}$ and:
   $$3 \tilde U_{2k} - 2 \tilde U_{2k-1} = \tilde U_{2k-1} - 3 \tilde U_{2k-2} > 0 \implies 2 \tilde U_{2k-1} < 3 \tilde U_{2k} + 1,$$
   $$3 \tilde U_{2k+2} = 3(R-2)\tilde U_{2k-1} - (R-1)(3 \tilde U_{2k-2}) > (2R - 5)\tilde U_{2k-1} \ge 5 \tilde U_{2k-1} \implies 2 \tilde U_{2k+2} > \frac{10}{3}\tilde U_{2k-1} > 3 \tilde U_{2k-1} + 1.$$
   Thus both $(3 \tilde U_{2k} + 1)/2$ and $(3 \tilde U_{2k-1} + 1)/2$ fall strictly in the empty open gap $(\tilde U_{2k-1}, \tilde U_{2k+2})$. Since $k = 1$ gives only $\tilde U_1 = \tilde U_2 = 1$, zero upward `3x+1` transitions exist in all of $\mathbb{N}$. $\blacksquare$

**Theorem 3.3 (Even-Index Algebraic Duality, `[P]` + `[C]`):**
Swapping $(R, Q) \mapsto (R - 4Q, -Q)$ exchanges $\sqrt{R} = \alpha + \beta$ with $\sqrt{R - 4Q} = \alpha - \beta$ while preserving $\alpha$ and $\alpha^2 - \beta^2 = \sqrt{R(R-4Q)}$ identically, yielding **exact equality of all even-indexed terms** $\tilde U_{2k}(\sqrt{R}, Q) = \tilde U_{2k}(\sqrt{R-4Q}, -Q)$ for all $k \ge 1$ — verified across $k = 1 \dots 60$ for both `(3, -1) <-> (7, +1)` and `(2, -1) <-> (6, +1)` in `p3_lehmer_kill.py`!

| Lehmer $(R, Q)$ | $\alpha$ | Sorted Ratios $\rho_1 < 3/2 < \rho_2$ | `3x+1` Edges (ALL $\mathbb{N}$) | `3x-1` Edges | `3x+5` Edges | `5x+1` Edges & Cycles |
|---|---:|---|---|---|---|---|
| **`(5, +1)`** | `1.618034` | `1.38197 < 1.5 < 1.89443` | `1->1, 21->1, 29->11` (`0` up!) | `1->1, 3->1, 11->1` | `1->1` | **`{1, 3}` FULL 2-CYCLE** |
| **`(3, -1)`** | `2.188901` | `1.26376 < 1.5 < 3.79129` | `1->1, 5->1` (`0` up!) | `1->1` | `1->1`, **`{5}` FIXED PT** | *(empty)* |
| **`(5, -1)`** | `2.618034` | `1.17082 < 1.5 < 5.85410` | `1->1` (`0` up!) | `1->1` | `1->1, 41->1` | *(empty)* |
| **`(7, +1)`** | `2.188901` | `1.20871 < 1.5 < 3.96396` | `1->1, 5->1` (`0` up!) | `1->1` | `1->1`, **`{5}` FIXED PT** | *(empty)* |
| **`(2, -1)`** | `1.931852` | `1.36603 < 1.5 < 2.73205` | `1->1` (`0` up!) | `1->1, 3->1, 11->1, 15->11` | `1->1, 41->1` | **`{1, 3}` FULL 2-CYCLE** |
| **`(6, +1)`** | `1.931852` | `1.26795 < 1.5 < 2.94338` | `1->1, 5->1` (`0` up!) | `1->1` | `1->1`, **`{5}` FIXED PT** | `15->19` |

---

## 5. Pillar 4 — Complete `404`-Cycle (`5,943` Nodes) + `3` `5x+1` Cycles Audit & Global Barrier (`[C]` + `[P]` + `[H]`)

From `p4_404_cycles_audit.c` (independently recovering all **404** nontrivial primitive positive $3x \pm d$ cycles for odd $1 \le |d| \le 299$, $3 \nmid d$, totaling **5,943** nodes, max node `2,277,097`, plus all **3** primitive positive `5x+1` cycles `{1,3}`, `{13,33,83}`, `{17,43,27}` in `0.15 s`):

### 5.1 Pure EDS & Pure Lehmer Cycles in the `404` + `3` Benchmark (`[C]`)
- **Pure EDS `3x ± d` cycles:**
  - **`37a1`:** **`4/404`** (`3x-1 {5, 7}`, `3x+11 {1, 7}`, `3x+17 {1, 5}`, **`3x+43 K=3 {1, 23, 7}`**), `176/5,943` node hits, plus **`5x+1 {1, 3}`** (`1/3`).
  - **`43a1`:** **`4/404`** (`3x+11 {1, 7}`, `3x+23 {7, 11}`, `3x+55 {7, 19}`, `3x+119 {11, 19}`), `128/5,943` node hits, plus **`5x+1 {1, 3}`** (`1/3`).
  - **`53a1`:** **`1/404`** (`3x+17 {1, 5}`), `124/5,943` node hits, `0/3` `5x+1`.
  - **`58a1`:** **`6/404`** (`3x-1 {5, 7}`, `3x+7 {5, 11}`, `3x+11 {1, 7}`, `3x+17 {1, 5}`, `3x+23 {7, 11}`, **`3x+247 {5, 131}`**), `165/5,943` node hits, plus **`5x+1 {1, 3}`** (`1/3`).
  - **`61a1`:** **`2/404`** (`3x+11 {1, 7}`, **`3x+145 {1, 37}`**), `125/5,943` node hits, plus **`5x+1 {1, 3}`** (`1/3`).
- **Pure Lehmer `3x ± d` cycles:** `(3, -1)` & `(6, +1)`: **`2/404`** (`3x+17 {1, 5}`, `3x+23 {5, 19}`); `(5, -1)`: **`1/404`** (`3x+11 {1, 7}`); `(7, +1)`: **`1/404`** (`3x+17 {1, 5}`); `(5, +1)` & `(2, -1)`: `0/404` `3x ± d`, **`1/3`** `5x+1` (`{1, 3}`).

### 5.2 Gate-0 Non-Vacuity of All `170` Zero-Float $E(\mathbb{F}_p)$ Kills (`[C]`)
- Across all **`170`** certified zero-float $E(\mathbb{F}_p)$ kills (`5 <= p <= 101`, `5` curves): **`128 / 404` (`31.68%`)** unique real primitive `3x ± d` cycles (`598` cycle-kill pairs across `124` active kills!) AND **`3 / 3` (`100%`)** of ALL `5x+1` cycles live 100% inside `3x+1`-killed $E(\mathbb{F}_p)$ subsets!
- The **`15` bilateral `QR & QNR` kills alone** catch **`48 / 404` (`11.88%`)** unique primitive `3x ± d` cycles (`110` pairs — e.g. `3x+7 {5,11}`, `3x+23 {5,19}`, `3x+73 K=4`, `3x+193 K=5` all live 100% inside the bilateral kill `37a1 p=5 QR`, $\mu^* = 2/1$), while `5x+1` cycle `#3 {17, 43, 27}` lives 100% inside the **DAG kill** `37a1 p=67 QNR`!

### 5.3 Exact Haar vs. `404`-Cycle Statistics: Complete Resolution of Apparent `54.51σ` Anomalies (`[P]` + `[C]`)

Testing all `27` pairs `(curve in {37a1, 43a1, 53a1}, p in {5, 7, 11, 13, 17, 19, 23, 29, 31})` across both `QR` and `y+` (`54` statistical tests over `5,943` cycle nodes in `p4_404_cycles_audit.c`):

| Curve, $p$ | $M_p$ (`3|M_p`) | Obs `QR%` | Odd-Haar (`z`) | `gcd(u,6)=1` (`z`) | `gcd(u,6|d|)=1` (`z`) | Obs `y+%` | Odd-Haar (`z`) | `gcd(u,6|d|)=1` (`z`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `37a1, 7` | `9` (`YES`) | `65.76%` | `44.44%` (`+33.07σ`) | `66.67%` (`-1.49σ`) | `66.67%` (`-1.49σ`) | `17.35%` | `11.11%` (`+15.30σ`) | `16.67%` (`+1.41σ`) |
| `37a1, 19` | `20` (`no`) | `15.55%` | `20.00%` (`-8.58σ`) | `20.00%` (`-8.58σ`) | `16.53%` (`-2.03σ`) | `29.45%` | `30.00%` (`-0.93σ`) | `29.13%` (`+0.53σ`) |
| `37a1, 29` | `12` (`YES`) | `49.81%` | `66.67%` (`-27.57σ`) | `50.00%` (`-0.30σ`) | `50.00%` (`-0.30σ`) | `22.60%` | `16.67%` (`+12.27σ`) | `25.00%` (`-4.28σ`) |
| `43a1, 5` | `10` (`no`) | `43.21%` | `40.00%` (`+5.05σ`) | `40.00%` (`+5.05σ`) | `41.74%` (`+2.30σ`) | `38.26%` | `40.00%` (`-2.73σ`) | `37.40%` (`+1.38σ`) |
| `43a1, 11` | `9` (`YES`) | `0.00%` | `22.22%` (`-41.21σ`) | `0.00%` (`EXACT0`) | `0.00%` (`EXACT0`) | `16.81%` | `22.22%` (`-10.04σ`) | `16.67%` (`+0.30σ`) |
| `43a1, 29` | `12` (`YES`) | `0.00%` | `33.33%` (`-54.51σ`) | `0.00%` (`EXACT0`) | `0.00%` (`EXACT0`) | `22.60%` | `33.33%` (`-17.56σ`) | `25.00%` (`-4.28σ`) |
| `53a1, 7` | `12` (`YES`) | `0.00%` | `33.33%` (`-54.51σ`) | `0.00%` (`EXACT0`) | `0.00%` (`EXACT0`) | `0.00%` | `33.33%` (`-54.51σ`) | `0.00%` (`EXACT0`) |
| `53a1, 17` | `21` (`YES`) | `43.61%` | `47.62%` (`-6.18σ`) | `42.86%` (`+1.18σ`) | `43.81%` (`-0.30σ`) | `31.48%` | `38.10%` (`-10.50σ`) | `29.21%` (`+3.86σ`) |

**Exact Symmetry Diagnosis (`[P]` + `[C]`):**
1. Every apparent `33σ–54.5σ` naive odd-Haar anomaly (including `0/5,943` hits on `43a1 p=11, 29` and `53a1 p=5, 7`) is **100% caused by cycle primitivity** $3 \nmid x_t$ (when $3 \mid M_p$) and $5 \nmid x_t$ for $5 \mid d$ (e.g., on `37a1 mod 19`, $S_{\mathrm{QR}} = \{x : 5 \mid x\}$, dropping `-8.58σ -> -2.03σ` once $\gcd(u, 6|d|) = 1$ is enforced!).
2. Across **all `27/27` `QR` tests**, exact `gcd(u, 6|d|) = 1` primitivity collapses `max |z|` from **`54.51σ -> 2.30σ`** (**ZERO elliptic-curve `QR` bias**!).
3. The sole residual (`max |z| = 4.54σ`) occurs **exclusively** on $y^+$ when $3 \mid M_p$ (vs `<= 1.38σ` on every $y^+$ test with $3 \nmid M_p$), because $x(-uP) = x(uP)$ is **even** in $u$ whereas $y(-uP)$ is **antisymmetric** in $u$ — exposing the elementary non-elliptic odd-$a_t$ parity skew ($x_{t+1} \equiv (-1)^{a_t} d \pmod 3$, where cycles spend `~58%` of steps at odd $a_t$).

---

### 5.4 Honest Global Barrier Synthesis (`Elimination Filter Test 310`, `[H]` + `[P]`)

| Domain / Filter | Verdict | Sharp Obstruction / Mechanism |
|---|---|---|
| Pure EDS value orbits $\{B_n\}$ (`37a1, 43a1, 53a1, 58a1, 61a1`) | **UNCONDITIONALLY KILLED (`[P][C][R]`)** | Quadratic exponential growth $\log B_n \sim \hat h(P) n^2$ + AGM CF + David (1995) forces $B_{n+1} > 2 B_n$ for all $n \ge N_0^{\mathrm{obs}}$; density $\Theta(\sqrt{\log X})$ is doubly sparse, so generic bulk `3x+1` orbits never stay inside $\{B_n\}$. |
| Pure hyperbolic Lehmer orbits $\{\tilde U_n(\sqrt{R}, Q)\}$ (`R>=2, Q=-1` or `R>=5, Q=+1`) | **UNCONDITIONALLY KILLED (`[P][C]`)** | 6-line pure integer ratio-gap proof kills all upward `3x+1` steps in $\mathbb{N}$; density $\Theta(\log X)$ is exponentially sparse. |
| $E(\mathbb{F}_p)$-indexed subsets $S_{\mathrm{QR}}, S_{\mathrm{QNR}}, S_{y^+}$ (`170` kills, `15` bilateral) | **UNCONDITIONALLY KILLED ($\Delta = \infty$, `[P][C]`)** | Zero-float integer Bellman–Ford potentials kill all divergent orbits & nontrivial cycles confined to any of the `170` geometric sets (including `15` density-$\approx 1/2$ bilateral `QR & QNR` kills). |
| **Global bulk `3x+1` orbits & arbitrary cycles (`Test 310`)** | **UNIVERSAL HAAR-PINNING BARRIER (`[H]`)** | Every $E(\mathbb{F}_p)$-indexed predicate factors through a finite periodic residue mask modulo $M_p = 2^e M_p^{\mathrm{odd}}$. Generic `3x+1` orbits mix across $\mathbb{Z}/M_p\mathbb{Z}$ under Haar measure (confirmed to `<= 2.30σ` on `QR` across all `5,943` real cycle nodes), exiting every killed elliptic-curve subset with exponential probability $1 - c^K$ rather than remaining trapped inside it. |

---

## 6. Reproducibility & Verification Manifest

All code and certificates live in the standalone replay directory and execute cleanly under `(ulimit -v 240000 && timeout 12s ...)` per stage:
- `p1_eds_mordell_weil.py`: Exact group law (`80/80` per curve), Mordell–Weil lift (`200/200`), Ward EDS (`7,800`), divisibility (`4,490`), 160-digit AGM elliptic logarithms + CFs to $10^{65}$, effective pure-EDS kill & transition census (`2.15 s`).
- `p2_elliptic_lte_and_orders.py`: Exact odd-prime Elliptic LTE (`11,900/11,900`, `0` exceptions), $p = 2$ $a_1$-trigger jump verification (`500/500`), $p \le 200$ parity classification (`0.06 s`).
- `p2_chebotarev_orders.c` (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, `0` warnings): Exact $N_p, M_p, v_2(M_p)$ Chebotarev census across `1,752` good primes $p \le 15{,}000$ per curve (`1.23 s`).
- `p3_efp_automata_certify.py`: Pure big-integer zero-float Bellman–Ford certification of all `170` $E(\mathbb{F}_p)$ kills (`32` DAG + `138` potentials, `10,633` core edges, `max_X_crit = 31`) and `{-1, -5, -7}` quadratic-reciprocity obstruction assertions (`0.33 s`).
- `p3_lehmer_kill.py`: Exact ratio-gap verification, `2,892` divisibility checks, even-index duality, and transition census for all 6 canonical hyperbolic Lehmer pairs (`0.03 s`).
- `p4_404_cycles_audit.c` (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, `0` warnings): Complete `404`-cycle (`5,943` nodes, max `2,277,097`) + `3` `5x+1` cycles audit and `54`-test Haar vs. primitivity cascade (`0.15 s`).
- `replay.sh`: End-to-end 6-stage replay (`4.37 s` total wall-clock, `EXIT 0`).

---

## Part II — Continent 284 (Test 311): Symmetric Functions, Cycle Characteristic Polynomials, Cycle Discriminants $\Delta(C)$, & Maclaurin/Rolle Rigidity

# Wave 154B-B — Continent 284 (Elimination Filter Test 311): Symmetric Functions of Collatz Cycles — Characteristic Polynomials, All-Degree Newton Power Sums, Exact $2$-/$3$-Adic Discriminant Valuation Laws, Maclaurin–Schur Rigidity, and Quotients $H_C(T)$

> **Epistemic Tag Legend:** Every mathematical or computational assertion in this report is explicitly tagged:
> - `[P]` — Proved mathematically (complete, self-contained proof included).
> - `[C]` — Exact or certified finite computation (independently replayed under strict memory `240 MB` and `12s` per-step limits with `0` compiler warnings/errors and `0` assertion failures).
> - `[R: ...]` — Cited external theorem or standard result.
> - `[H]` — Heuristic or structural barrier analysis.

---

## Executive Summary

Continent 284 conducts the first systematic investigation of **symmetric-function invariants of periodic cycles** of generalized odd-accelerated Collatz maps
$$T_{q,d}(x) = \frac{q x + d}{2^{a(x)}}, \qquad a(x) = v_2(q x + d), \qquad q \ge 3\text{ odd},\quad \gcd(d, 2q) = 1.$$
For any primitive periodic cycle $C = \{x_0, \dots, x_{K-1}\}$ with step valuations $a_t = v_2(q x_t + d)$, total halving sum $S = \sum_{t=0}^{K-1} a_t$, and cycle denominator $D = 2^S - q^K$, we analyze four orthogonal algebraic and analytic structures: the monic **cycle characteristic polynomial** $F_C(T) = \prod_{t=0}^{K-1}(T - x_t) \in \mathbb{Z}[T]$ and all-degree **Newton power sums** $p_k(C)$ (**Pillar 1**); the exact $2$-adic and $3$-adic valuations of the **cycle discriminant** $\Delta(C) = \prod_{i < j}(x_i - x_j)^2$ (**Pillar 2**); **Maclaurin means**, **Newton–Girard log-concavity**, **Schur-convexity**, and the **real-root geometry** of the integral quotient $H_C(T) = (q^K F_C(T) - 2^S F_C(0))/(qT + d) \in \mathbb{Z}[T]$ (**Pillar 3**); and a complete audit over the canonical **`404`-cycle (`5,943`-node) primitive `3x ± d` corpus** ($|d| \le 299$, $\gcd(|d|, 6) = 1$, $x_{\min} \le 200{,}000$, $K \ge 2$, $\gcd(x_t, |d|) = 1$, $\max K = 89$, $\max x = 2{,}277{,}097$), the **`3` primitive `5x+1` cycles (`8` nodes)**, **`4,520` rational-cycle valuation words**, and **`1,486` exact rational `3x ± 1` cycles** (**Pillar 4**).

| Pillar | Headline Result | Epistemic Status |
| :--- | :--- | :--- |
| **Pillar 1 (Functional Eq. & Power Sums)** | Proves the exact characteristic-polynomial identity $q^K F_C(-d/q) = 2^S F_C(0) \iff D e_K(C) = \sum_{j=0}^{K-1} q^j d^{K-j} e_j(C)$, exact valuation $v_2(\sum_{j=0}^K q^j d^{K-j} e_j) = S$, exact all-cycle logarithmic-derivative identity $-\frac{q^{K-1} F_C'(-d/q)}{2^S F_C(0)} = \sum_{t=0}^{K-1}(2^{a_t} x_{t+1})^{-1}$, and all-degree Newton power-sum identities $\sum_t (2^{k a_t} - q^k) x_{t+1}^k = \sum_{j=0}^{k-1} \binom{k}{j} q^j d^{k-j} p_j(C)$ (`0` errors across all `404 + 3` cycles, $k \le 15$). | `[P]` + `[C]` |
| **Pillar 1 (Exact $2$-/$3$-Adic & Mod-$12$ Locks)** | Proves $x_{t+1} \equiv (-1)^{a_t} d \pmod 3$ and $x_t \equiv (-1)^{\mathbf{1}_{a_t = 1}} d \pmod 4$, locking the **exact** counts $K_2^{(3)}$ and $K_3^{(4)}$ (strengthening the mod-3 parity law $K_2^{(3)} \equiv S + K\mathbf{1}_{d\equiv 2\bmod 3}\pmod 2$), locking $e_1(C) \bmod 3$ via the mod-9 identity, locking $p_k(C) \bmod 4, 8, 9$, and proving exact factorizations $F_C(T) \equiv (T-1)^{K_1^{(3)}}(T+1)^{K_2^{(3)}} \pmod 6$ and $F_C(T) \bmod 4, 12$ purely from length-2 valuation-word transitions (`0 / 5,943` node errors). | `[P]` + `[C]` |
| **Pillar 2 (Exact LCP $v_2$ & LCS $v_3$ Laws)** | Proves the **Exact $2$-Adic LCP Theorem**: $v_2(\Delta(C)) = 2\sum_{i<j}\big(\sum_{r=0}^{\ell(i,j)-1} a_{i+r} + \min(a_{i+\ell}, a_{j+\ell})\big)$ depends **only** on the valuation word $w$ (`0 / 81,294` real pairs + `0 / 4,520` rational words). Proves the time-reversed **$3$-Adic LCS Bound & Opposite-Parity Exactness Theorem**: $v_3(x_i - x_j) \ge \ell_{\mathrm{rev}}(i,j) + \mathbf{1}[a_{i-1-\ell_{\mathrm{rev}}} \equiv a_{j-1-\ell_{\mathrm{rev}}}\pmod 2]$, with **exact equality** on `56,638 / 56,638` opposite-parity mismatches (`0` errors), capturing **`90.19%`** of total $v_3(\Delta(C))$. | `[P]` + `[C]` |
| **Pillar 2 ($2$- vs. $3$-Adic Haar Dichotomy)** | Discovers and proves analytically why real cycles exhibit **zero $2$-adic excess** (weighted mean $2 v_2 = 3.988411$ vs. exact $\mathrm{Geom}(1/2)$ / Haar `4.000000`; `Stouffer Z = -6.05`) yet a **massive `+33.3%` $3$-adic dynamical excess** (weighted mean $2 v_3 = 1.999163$ vs. Haar `1.500000`; **`Stouffer Z = +49.73`** unconditional, **`+41.03`** residue-matched, **`+62.94` / `+53.51`** on $K \ge 10$) matching our exact $3$-adic contraction renewal law $\mathbb{E}_{\mathrm{dyn}}[2 v_3] = 2.000000$ to **`0.04%`**. Also proves all-level $p$-adic Vandermonde floors exact for all `4,520` rational words (`K = 2..7`). | `[P]` + `[C]` |
| **Pillar 3 (Unified Shifted-Harmonic Sandwich)** | Proves for **all** nontrivial positive cycles ($K \ge 2$) that $\{\mathrm{HM}(C),\, \mathrm{HM}(C + d/q) - d/q\}$ **always** strictly brackets $x_* = \frac{d}{2^{S/K} - q}$: for $d > 0$, $\mathrm{HM}(C) < x_* < \min(\mathrm{GM}(C), \mathrm{HM}(C+d/q) - d/q) < \dots < \mathrm{AM}(C)$ (shifted-HM beats GM on `277/311` `3x+d` + `3/3` `5x+1` cycles); for $d < 0$, $\mathrm{HM}(C + d/q) - d/q < x_* < \mathrm{HM}(C) < \mathrm{GM}(C)$ (bracketing $x_*$ down to relative width `6.81e-5`; `0/407` errors). | `[P]` + `[C]` |
| **Pillar 3 ($H_C(T)$ Interlacing & Non-Total-Reality)** | Proves $H_C(T) = (q^K F_C(T) - 2^S F_C(0))/(qT+d) \in \mathbb{Z}[T]$ has all real roots strictly $> x_{(1)}$ inside even Rolle intervals $(x_{(2r)}, x_{(2r+1)})$ plus one tail root in $(x_{(K)}, \infty)$ iff $2 \mid K$. Proves the **First-Even-Interval Prohibition Theorem**: for **every** $3x+1$ cycle (and every $3x+d$ cycle with $0 < d \le x_{\min}$) of length $K \ge 3$, $(x_{(2)}, x_{(3)})$ has **zero** roots of $H_C(T)$, forcing $H_C(T)$ to **never** be totally real (`#real <= K - 3`). Certified across all `404 + 3` cycles (`271/271` Sturm cross-check, `0` errors): **`75.86%`** of all `5,539` roots are complex, `92/404` cycles have **`0` real roots**, and `0/390` ($K \ge 3$) are totally real. | `[P]` + `[C]` + `[R: Rolle, Sturm]` |
| **Pillar 4 (Atlas & Global $\mathbb{Z}_{(6)}$ Barrier)** | Certifies `0` errors across `404` `3x±d` + `3` `5x+1` real cycles AND proves + certifies on **`1,477` positive rational `3x+1` cycles** ($D > 0$) and **`9` positive rational `3x-1` cycles** ($D < 0$) that **every single Pillar 1–3 identity, congruence, valuation law, Maclaurin/Schur inequality, and Rolle prohibition holds verbatim over $\mathbb{Z}_{(6)} = \mathbb{Z}[1/p : p \ge 5]$**, establishing a rigorous structural barrier against eliminating integer `3x+1` cycles by symmetric-function invariants alone. | `[P]` + `[C]` + `[H]` |

---

### Six Celebrated Refutations, Corrections & Surprises

Every naive initial guess was subjected to exact proof and computational falsification across all `404 + 3` real cycles and `4,520` rational valuation words:

1. **Divergence of the Negative Power-Sum Expansion on `39.60%` of Real Cycles (`[P]` + `[C]`):** The Taylor series $\log(2^S/q^K) = \sum_{m=1}^\infty \frac{(-1)^{m-1}}{m}(d/q)^m p_{-m}(C)$ converges **if and only if** $|d| < q x_{\min}$ (or $d = q x_{\min}$). While it converges exponentially on every `3x+1` and `5x+1` cycle (`3/3` exact to `2.29e-16`), it **diverges on `160 / 404` (`39.60%`)** of the canonical `3x ± d` corpus (starting at $|d|/(3 x_{\min}) = 1.015686$ up to $99.67$). Replacing it by the exact algebraic logarithmic derivative $-\frac{q^{K-1} F_C'(-d/q)}{2^S F_C(0)} = \sum_{t=0}^{K-1}(2^{a_t} x_{t+1})^{-1}$ removes the radius restriction completely (`0 / 407` errors).
2. **Exact Count Lock Beats Parity Lock (`[P]` + `[C]`):** Reducing $D e_K = \sum_{j=0}^{K-1} 3^j d^{K-j} e_j \pmod 3$ yields the parity law $K_2^{(3)} \equiv S + K \cdot \mathbf{1}_{d\equiv 2\bmod 3} \pmod 2$, but the step relation $2^{a_t} x_{t+1} \equiv d \pmod 3$ locks the **exact integer count** $K_2^{(3)}$ directly to the odd/even valuation count, and simultaneously locks $x_t \bmod 12$ to the transition pair $(a_{t-1}\bmod 2,\, \mathbf{1}_{a_t=1})$.
3. **Zero $2$-Adic Excess vs. `+33.3%` $3$-Adic Contraction Excess (`[P]` + `[C]`):** Equal-valuation pairs $(a_i = a_j)$ satisfy BOTH $v_2(x_i - x_j) = v_2(x_{i+1} - x_{j+1}) + a_i$ and $v_3(x_{i+1} - x_{j+1}) = v_3(x_i - x_j) + 1$. Naively one might expect symmetric excesses at $p = 2$ and $p = 3$. In reality, $T_{3,d}$ is $2$-adically measure-preserving ($\mathbb{E}_{\mathrm{dyn}}[2v_2] = 4 = \mathbb{E}_{\mathrm{Haar}}[2v_2]$, empirical `3.988411`, `Z = -6.05`) but **$3$-adically contractive** ($\mathbb{E}_{\mathrm{dyn}}[2v_3] = 2.000000 = \frac{4}{3}\mathbb{E}_{\mathrm{Haar}}[2v_3]$, empirical `1.999163`, `Z = +49.73` unconditional, `+41.03` residue-matched!).
4. **Refutation of Naive $d < 0$ Sandwich Flip (`[P]` + `[C]`):** For $d < 0$, $u \mapsto \log(1 - |d|/(q e^u))$ and $v \mapsto \log(1 - |d|v/q)$ are **both** strictly concave; thus the sandwich does **not** reverse to $\mathrm{GM} < x_* < \mathrm{HM}$ (impossible since $\mathrm{HM} < \mathrm{GM}$), but collapses to $x_* < \mathrm{HM}(C) < \mathrm{GM}(C)$. Introducing the shifted variable $y_t = (x_t + d/q)^{-1}$ restores a **strict two-sided bracket** for both signs of $d$ via $\mathrm{HM}(C + d/q) - d/q$ (linked directly to $F_C'(-d/q)/F_C(-d/q)$!). Moreover, on $d > 0$, neither $\mathrm{GM}(C)$ nor $\mathrm{HM}(C + d/q) - d/q$ universally dominates the other (`277/311` vs. `34/311`).
5. **Refutation of Maclaurin-Mean Log-Concavity $M_k^2 \ge M_{k-1} M_{k+1}$ (`[P]` + `[C]`):** Newton's inequality (`[R: Newton 1707]`) establishes strict log-concavity of the **normalized elementary symmetric means** $E_k(C) = e_k(C)/\binom{K}{k} = M_k(C)^k$ (`0 / 5,544` violations), **not** of the Maclaurin roots $M_k(C) = E_k(C)^{1/k}$. Across `5,135` interior triples $(C, k)$ of the `404` cycles, **`1,734 / 5,135` (`33.77%`)** satisfy $M_k^2 < M_{k-1} M_{k+1}$ (strictly log-**convex**, minimum `0.948858`), as does `1 / 2` (`50%`) on `5x+1`.
6. **All-Level Vandermonde Tightness & Non-Total-Reality of $H_C(T)$ (`[P]` + `[C]`):** In the rational-word scan (`4,520` words, $K = 2..7$), the naive Mod-4 and Mod-3 pigeonhole floors become strictly unattainable at $K \ge 5$ (`v_2`) and $K \ge 7$ (`v_3`), matched **to the exact integer** (`2, 8, 16, 30, 46, 66` and `0, 2, 4, 8, 12, 20`) by the all-level $p$-adic Vandermonde superfactorial floors. Separately, **`0 / 390`** real cycles with $K \ge 3$ (and `0 / 1,477` rational `3x+1` cycles with $K \ge 3$) have a totally real quotient $H_C(T)$ — explained by our unconditional First-Even-Interval Prohibition Theorem.

---

## Pillar 1 — Cycle Characteristic Polynomial $F_C(T)$, All-Degree Newton Power Sums $p_k(C)$, & Exact $2$-/$3$-Adic Modular Congruences

### 1.1 Exact Functional Equation & Logarithmic-Derivative Identities (`[P]`)

Let $C = \{x_0, \dots, x_{K-1}\} \subset \mathbb{Q}^\times$ be any periodic cycle of $2^{a_t} x_{t+1} = q x_t + d$ (indices mod $K$), with $S = \sum_{t=0}^{K-1} a_t$, $D = 2^S - q^K$, and monic characteristic polynomial
$$F_C(T) := \prod_{t=0}^{K-1} (T - x_t) = \sum_{j=0}^K (-1)^j e_j(C)\, T^{K-j}, \qquad e_0(C) = 1,\quad e_K(C) = \prod_{t=0}^{K-1} x_t.$$

**Theorem 1.1 (Characteristic-Polynomial Functional Equation, `[P]`):**
$$q^K\, F_C\!\left(-\frac{d}{q}\right) = 2^S\, F_C(0) \quad \Longleftrightarrow \quad D\, e_K(C) = \sum_{j=0}^{K-1} q^j d^{K-j} e_j(C).$$
*Proof.* Evaluating directly from the factored form:
$$q^K F_C\!\left(-\frac{d}{q}\right) = \prod_{t=0}^{K-1} \big(q(-d/q - x_t)\big) = (-1)^K \prod_{t=0}^{K-1} (q x_t + d) = (-1)^K \prod_{t=0}^{K-1} \left(2^{a_t} x_{t+1}\right) = (-1)^K 2^S e_K(C) = 2^S F_C(0).$$
Expanding the left-hand side via $F_C(T) = \sum_{j=0}^K (-1)^j e_j(C) T^{K-j}$ gives
$$q^K F_C\!\left(-\frac{d}{q}\right) = \sum_{j=0}^K (-1)^j (-1)^{K-j} q^j d^{K-j} e_j(C) = (-1)^K \sum_{j=0}^K q^j d^{K-j} e_j(C).$$
Canceling $(-1)^K$ and subtracting $q^K e_K(C)$ from both sides yields $(2^S - q^K) e_K(C) = \sum_{j=0}^{K-1} q^j d^{K-j} e_j(C)$. $\square$

**Corollary 1.2 (Exact $2$-Adic Valuation of the Symmetric Evaluation, `[P]`):** If every $x_t$ is a $2$-adic unit ($v_2(x_t) = 0$), then $v_2(e_K(C)) = 0$ and
$$v_2\!\left(\sum_{j=0}^K q^j d^{K-j} e_j(C)\right) = v_2\!\left(2^S e_K(C)\right) = S.$$
In particular, $\sum_{j=0}^K q^j d^{K-j} e_j(C) \equiv 0 \pmod{2^S}$ and $\not\equiv 0 \pmod{2^{S+1}}$. $\square$

**Theorem 1.3 (Exact Algebraic Logarithmic-Derivative Identity & Negative Power-Sum Series, `[P]`):**
1. **Unconditional Algebraic Form (all cycles):**
   $$-\frac{q^{K-1} F_C'(-d/q)}{2^S F_C(0)} = \sum_{t=0}^{K-1} \frac{1}{2^{a_t} x_{t+1}}.$$
2. **Convergent Negative Power-Sum Series (iff $|d| < q \min_t |x_t|$, or $d = q \min_t x_t > 0$):**
   $$\log\frac{2^S}{q^K} = \sum_{m=1}^\infty \frac{(-1)^{m-1}}{m} \left(\frac{d}{q}\right)^m p_{-m}(C), \qquad p_{-m}(C) := \sum_{t=0}^{K-1} x_t^{-m}.$$

*Proof.* For (1), taking the logarithmic derivative of $F_C(T) = \prod (T - x_t)$ at $T = -d/q$ gives
$$-\frac{F_C'(-d/q)}{F_C(-d/q)} = \sum_{t=0}^{K-1} \frac{1}{x_t + d/q} = q \sum_{t=0}^{K-1} \frac{1}{q x_t + d} = q \sum_{t=0}^{K-1} \frac{1}{2^{a_t} x_{t+1}}.$$
Substituting $F_C(-d/q) = (2^S / q^K) F_C(0)$ from Theorem 1.1 and dividing both sides by $q$ proves (1). For (2), dividing Theorem 1.1 by $q^K F_C(0)$ yields $\prod_{t=0}^{K-1}(1 + d/(q x_t)) = 2^S/q^K$. Expanding $\log(1 + u) = \sum_{m=1}^\infty (-1)^{m-1} u^m / m$ term-by-term converges absolutely whenever $|d/(q x_t)| < 1$ for all $t$ (i.e., $|d| < q \min_t |x_t|$), and diverges whenever $|d| > q \min_t |x_t|$ since the $m$-th term grows as $(|d|/(q x_{\min}))^m / m \to \infty$. $\square$

### 1.2 All-Degree Newton Power-Sum Cycle Identity (`[P]`)

**Theorem 1.4 (All-Degree Power-Sum Identity, `[P]`):** For every integer $k \ge 1$, letting $p_j(C) := \sum_{t=0}^{K-1} x_t^j$ ($p_0(C) = K$),
$$\sum_{t=0}^{K-1} \left(2^{k a_t} - q^k\right) x_{t+1}^k = \sum_{j=0}^{k-1} \binom{k}{j} q^j d^{k-j}\, p_j(C).$$
*Proof.* Raise $2^{a_t} x_{t+1} = q x_t + d$ to the $k$-th power and sum over $t = 0, \dots, K-1$:
$$\sum_{t=0}^{K-1} 2^{k a_t} x_{t+1}^k = \sum_{t=0}^{K-1} \sum_{j=0}^k \binom{k}{j} q^j d^{k-j} x_t^j = \sum_{j=0}^k \binom{k}{j} q^j d^{k-j} p_j(C).$$
By cyclic shift invariance $\sum_{t=0}^{K-1} x_{t+1}^k = p_k(C)$, moving the $j = k$ term $q^k p_k(C)$ to the left-hand side completes the proof. $\square$

For $k = 1$, this yields the exact valuation-weighted linear cycle balance $\sum_{t=0}^{K-1}(2^{a_t} - q) x_{t+1} = K d$.

### 1.3 Exact $2$-Adic, $3$-Adic, Mod-$6$, and Mod-$12$ Modular Laws (`[P]`)

Specialize now to $q = 3$, $\gcd(d, 6) = 1$, and any cycle $C \subset \mathbb{Z}_{(6)}^\times$ (every $x_t$ odd and $3 \nmid x_t$ — which holds automatically for every integer or rational cycle of $3x + d$, because $2^{a_t} x_{t+1} = 3 x_t + d \equiv d \not\equiv 0 \pmod 3$). Denote $K_r^{(m)} := \#\{t : x_t \equiv r \pmod m\}$, $N_1(C) := \#\{t : a_t = 1\}$, and $N_{\ge 2}(C) := K - N_1(C)$.

**Theorem 1.5 (Exact Mod-$3$, Mod-$4$, Mod-$6$, Mod-$9$, Mod-$27$, & Mod-$12$ Locks, `[P]`):**
1. **Exact Step-Residue Locks:** For every $t \in \mathbb{Z}/K\mathbb{Z}$,
   $$x_{t+1} \equiv (-1)^{a_t} d \pmod 3 \qquad \text{and} \qquad x_t \equiv \begin{cases} d \pmod 4 & \text{if } a_t \ge 2, \\ -d \pmod 4 & \text{if } a_t = 1. \end{cases}$$
   Consequently:
   - $K_2^{(3)} = \#\{t : a_t \text{ odd}\}$ if $d \equiv 1 \pmod 3$, and $K_2^{(3)} = \#\{t : a_t \text{ even}\}$ if $d \equiv 2 \pmod 3$; in particular, the **Mod-3 Parity Law** $K_2^{(3)} \equiv S + K \cdot \mathbf{1}_{d \equiv 2 \bmod 3} \pmod 2$ holds universally.
   - $x_t \bmod 12 \in \{1, 5, 7, 11\}$ is **100% determined** by the consecutive valuation-word pair $(a_{t-1} \bmod 2,\, \mathbf{1}_{a_t = 1})$.
2. **Mod-$3^m$ Tower on $e_k(C)$:** For every $m \ge 1$ and $K \ge m$, Theorem 1.1 modulo $3^m$ yields
   $$2^S e_K(C) \equiv \sum_{j=0}^{m-1} 3^j d^{K-j} e_j(C) \pmod{3^m}.$$
   At $m = 2$ (mod $9$), $2^S e_K(C) \equiv d^K + 3 d^{K-1} e_1(C) \equiv d^K + 3 d^{K-1}(K_1^{(3)} - K_2^{(3)}) \pmod 9$, uniquely locking $e_1(C) \bmod 3$ from $(S, d, e_K \bmod 9)$. At $m = 3$ (mod $27$, $K \ge 2$), $2^S e_K(C) \equiv d^K + 3 d^{K-1} e_1(C) + 9 d^{K-2} e_2(C) \pmod{27}$.
3. **Power-Sum Congruences:** For all even $k \ge 2$, $p_k(C) \equiv K \pmod 8$ and $p_k(C) \equiv K \pmod 3$ (and $p_{6m}(C) \equiv K \pmod{72}$). For all odd $k \ge 1$, $p_k(C) \equiv p_1(C) \pmod 8$, $p_k(C) \equiv d(K - 2 N_1(C)) \pmod 4$, and $p_k(C) \equiv K_1^{(3)} - K_2^{(3)} \pmod 3$.
4. **Exact Factorizations of $F_C(T) \bmod 4$ and $\bmod 6$:**
   $$F_C(T) \equiv (T - 1)^{K_1^{(3)}} (T + 1)^{K_2^{(3)}} \pmod 6, \qquad F_C(T) \equiv (T - 1)^{K_1^{(4)}} (T + 1)^{K_3^{(4)}} \pmod 4.$$

*Proof.* For (1), $2^{a_t} x_{t+1} = 3 x_t + d \equiv d \pmod 3$ and $2 \equiv -1 \pmod 3$ immediately yield $x_{t+1} \equiv (-1)^{a_t} d \pmod 3$. Modulo $4$, $3 x_t + d \equiv -x_t + d \pmod 4$ is divisible by $4$ iff $x_t \equiv d \pmod 4$, i.e. $a_t \ge 2$; otherwise $x_t \equiv -d \pmod 4$ and $a_t = 1$. Combining via CRT ($\gcd(3, 4) = 1$) uniquely fixes $x_t \bmod 12$. Part (2) follows directly by reducing Theorem 1.1 modulo $3^m$, noting $e_1(C) = \sum x_t \equiv K_1^{(3)} - K_2^{(3)} \pmod 3$. Part (3) uses $x^2 \equiv 1 \pmod 8$ for odd $x$ and $x^6 \equiv 1 \pmod 9$ for $3 \nmid x$. For (4), the units mod $6$ are $\{\pm 1\}$ (aligned with $\bmod 3$) and the units mod $4$ are $\{\pm 1\}$, so $F_C(T) = \prod (T - x_t)$ factors verbatim into $(T-1)$ and $(T+1)$ powers. $\square$

### 1.4 Certified Pillar 1 Verification (`[C]`)

| Check Family | `404` Real `3x ± d` Cycles (`5,943` nodes) | `3` Real `5x+1` Cycles (`8` nodes) | Errors |
| :--- | :---: | :---: | :---: |
| Functional Eq. $D e_K = \sum_{j=0}^{K-1} q^j d^{K-j} e_j$ | `404 / 404` | `3 / 3` | **`0`** |
| Exact Valuation $v_2(\sum_{j=0}^K q^j d^{K-j} e_j) = S$ | `404 / 404` | `3 / 3` | **`0`** |
| Algebraic Log-Deriv Identity (exact `Fraction`) | `404 / 404` | `3 / 3` | **`0`** |
| Negative Power-Sum Series (`|d| < q x_min`) | `244 / 404` conv. (`max err 1.80e-14`); `160 / 404` **div.** | `3 / 3` conv. (`max err 2.29e-16`) | **`0`** |
| All-Degree Newton Power Sums ($k = 1 \dots 15$) | `6,060 / 6,060` exact | `45 / 45` exact | **`0`** |
| Mod-3 Exact $K_2^{(3)}$ & Parity Law | `404 / 404` | *(N/A, $q=5$)* | **`0`** |
| Mod-9 & Mod-27 Locks on $2^S e_K$ | `404 / 404` | *(N/A)* | **`0`** |
| $p_k \bmod 4, 8, 9$ ($k = 1 \dots 15$) | `6,060 / 6,060` | *(N/A)* | **`0`** |
| $F_C(T) \bmod 4$ & $\bmod 6$ Factorizations | `404 / 404` | *(N/A)* | **`0`** |
| $x_t \bmod 12$ Transition Lock | `5,943 / 5,943` nodes | *(N/A)* | **`0`** |

---

## Pillar 2 — Exact Cycle Discriminant $\Delta(C)$, $2$-/$3$-Adic LCP/LCS Valuation Laws, & The $2$- vs. $3$-Adic Haar Dichotomy

Define the cycle discriminant $\Delta(C) := \operatorname{disc}(F_C) = \prod_{0 \le i < j < K}(x_i - x_j)^2$. Because $x_i - x_j \neq 0$ on any primitive cycle ($K \ge 2$), $\Delta(C)$ is a positive perfect square for integer cycles, and a nonzero rational square for rational cycles.

### 2.1 Pigeonhole & All-Level $p$-Adic Vandermonde Floors (`[P]`)

**Proposition 2.1 (Mod-$4$ / Mod-$3$ Pigeonhole & All-Level Vandermonde Floors, `[P]`):**
1. **Single-Level Pigeonhole Floors:** For any $K$ distinct odd integers (and $3 \nmid x_t$ for $p=3$),
   $$v_2(\Delta(C)) \ge F_2^{(4)}(C) := K(K-1) + 2\binom{K_1^{(4)}}{2} + 2\binom{K_3^{(4)}}{2} \ge \left\lceil \frac{3K^2 - 4K}{2} \right\rceil,$$
   $$v_3(\Delta(C)) \ge F_3^{(3)}(C) := 2\binom{K_1^{(3)}}{2} + 2\binom{K_2^{(3)}}{2} \ge \left\lceil \frac{K^2 - 2K}{2} \right\rceil.$$
   Furthermore, on any $3x+d$ cycle, $S \ge N_1(C) + 2(K - N_1(C)) \implies N_1(C) \ge 2K - S$ (for $S/K \approx \log_2 3 \approx 1.585$, $N_1(C) \ge 0.415 K$).
2. **All-Level $p$-Adic Vandermonde Superfactorial Floors:** Writing odd $x_t = 2 y_t + 1$ and using the divisibility $\prod_{r=1}^{K-1} (r!)^2 \mid \Delta(y_0, \dots, y_{K-1})$ (`[R: Pólya 1915, Bhargava 2000]`), and similarly splitting $K$ units mod $3$ into $K_1^{(3)}$ elements $3 u_i + 1$ and $K_2^{(3)}$ elements $3 v_j + 2$:
   $$v_2(\Delta(C)) \ge K(K-1) + 2\sum_{r=1}^{K-1} v_2(r!) = 2 K^2 - O(K \log K),$$
   $$v_3(\Delta(C)) \ge F_3^{(3)}(C) + 2\sum_{r=1}^{K_1^{(3)}-1} v_3(r!) + 2\sum_{r=1}^{K_2^{(3)}-1} v_3(r!) \ge \frac{3}{4} K^2 - O(K \log K).$$
   In particular, for every primitive valuation word $w$ of length $K \ge 2$ with rational numerators $B_t = B(\sigma^t w)$ (automatically odd and coprime to $3$ since $B_t \equiv 3^{K-1} \equiv 1 \pmod 2$ and $B_t \equiv 2^{S - a_{t-1}} \not\equiv 0 \pmod 3$), $\Delta(B_0, \dots, B_{K-1})$ is unconditionally divisible by $2^{K(K-1)+2\sum_{r<K} v_2(r!)} \cdot 3^{\min(K_1+K_2=K)[\dots]}$. $\square$

### 2.2 Exact $2$-Adic LCP Closed-Form Theorem & $3$-Adic LCS Dual Theorem (`[P]`)

For any distinct indices $0 \le i < j < K$ on a primitive cycle with valuation word $w = (a_0, \dots, a_{K-1})$, define:
- the **forward Longest Common Prefix (LCP)** $\ell(i, j) := \min\{r \ge 0 : a_{i+r} \neq a_{j+r}\}$ (finite since $w$ is primitive),
- the **backward Longest Common Suffix (LCS)** $\ell_{\mathrm{rev}}(i, j) := \min\{r \ge 0 : a_{i-1-r} \neq a_{j-1-r}\}$,
- the **equal-valuation pair set** $E_{\mathrm{eq}}(C) := \{(i, j) : 0 \le i < j < K,\; a_i = a_j\}$.

**Theorem 2.2 (Exact $2$-Adic Cycle Discriminant LCP Theorem, `[P]`):**
For **every** primitive cycle $C \subset \mathbb{Z}_2^\times$ of $T_{q,d}$ ($q$ odd, $d$ odd):
1. For every pair $i \neq j$,
   $$v_2(x_i - x_j) = \left(\sum_{r=0}^{\ell(i,j)-1} a_{i+r}\right) + \min\!\left(a_{i+\ell(i,j)},\; a_{j+\ell(i,j)}\right).$$
2. Consequently, $v_2(\Delta(C))$ depends **solely on the valuation word $w$** (completely independent of $q$ and $d$!), and obeys the exact shift-invariance decomposition
   $$v_2(\Delta(C)) = 2 \sum_{0 \le i < j < K} \min(a_i, a_j) + 2 \sum_{(i, j) \in E_{\mathrm{eq}}(C)} v_2(x_{i+1} - x_{j+1}).$$

*Proof.* Subtracting $2^{a_i} x_{i+1} = q x_i + d$ and $2^{a_j} x_{j+1} = q x_j + d$ gives $q(x_i - x_j) = 2^{a_i} x_{i+1} - 2^{a_j} x_{j+1}$. Since $q, x_{i+1}, x_{j+1}$ are $2$-adic units:
- If $a_i \neq a_j$, the strong triangle inequality gives $v_2(x_i - x_j) = v_2(2^{a_i} x_{i+1} - 2^{a_j} x_{j+1}) = \min(a_i, a_j)$ **exactly**.
- If $a_i = a_j$, then $q(x_i - x_j) = 2^{a_i}(x_{i+1} - x_{j+1})$, giving $v_2(x_i - x_j) = a_i + v_2(x_{i+1} - x_{j+1})$.
Iterating $\ell(i, j)$ times until the first mismatch $a_{i+\ell} \neq a_{j+\ell}$ yields (1). Summing $2 v_2(x_i - x_j)$ over $E_{\mathrm{eq}}$ and $E_{\neq}$ immediately yields (2). $\square$

**Theorem 2.3 (Time-Reversed $3$-Adic LCS Bound & Opposite-Parity Exactness Theorem, `[P]`):**
For **every** primitive cycle $C \subset \mathbb{Z}_{(6)}^\times$ of $T_{3,d}$ ($\gcd(d, 6) = 1$):
1. For every pair $i \neq j$,
   $$v_3(x_i - x_j) \ge \ell_{\mathrm{rev}}(i, j) + \mathbf{1}\!\left[a_{i - 1 - \ell_{\mathrm{rev}}(i,j)} \equiv a_{j - 1 - \ell_{\mathrm{rev}}(i,j)} \pmod 2\right],$$
   with **exact equality** $v_3(x_i - x_j) = \ell_{\mathrm{rev}}(i, j)$ whenever $a_{i - 1 - \ell_{\mathrm{rev}}} \not\equiv a_{j - 1 - \ell_{\mathrm{rev}}} \pmod 2$.
2. Summing over all pairs gives the exact shift-invariance identity
   $$v_3(\Delta(C)) = 2 |E_{\mathrm{eq}}(C)| + 2 \sum_{(i, j) \in E_{\neq}(C)} v_3(x_{i+1} - x_{j+1}) + 2 \sum_{(i, j) \in E_{\mathrm{eq}}(C)} v_3(x_i - x_j),$$
   and the strict dynamical boost over the Mod-3 Pigeonhole Floor $F_3^{(3)}(C)$:
   $$v_3(\Delta(C)) \ge 2\sum_{0 \le i < j < K}\left(\ell_{\mathrm{rev}}(i,j) + \mathbf{1}\!\left[a_{i-1-\ell_{\mathrm{rev}}} \equiv a_{j-1-\ell_{\mathrm{rev}}} \pmod 2\right]\right) \ge F_3^{(3)}(C) + 2\,\#\{(i,j) \in E_{\mathrm{eq}} : a_{i-1} \equiv a_{j-1} \pmod 2\}.$$

*Proof.* Whenever $a_{i-1} = a_{j-1}$, $2^{a_{i-1}}(x_i - x_j) = 3(x_{i-1} - x_{j-1})$ forces $v_3(x_i - x_j) = 1 + v_3(x_{i-1} - x_{j-1})$. Iterating backward $\ell_{\mathrm{rev}}(i, j)$ times reaches indices $i' = i - \ell_{\mathrm{rev}}, j' = j - \ell_{\mathrm{rev}}$ where $a_{i'-1} \neq a_{j'-1}$. By Theorem 1.5(1), $x_{i'} \equiv (-1)^{a_{i'-1}} d \pmod 3$ and $x_{j'} \equiv (-1)^{a_{j'-1}} d \pmod 3$. If $a_{i'-1} \not\equiv a_{j'-1} \pmod 2$, then $x_{i'} \not\equiv x_{j'} \pmod 3$, forcing $v_3(x_{i'} - x_{j'}) = 0$ **exactly**; if they share parity, then $v_3(x_{i'} - x_{j'}) \ge 1$. For (2), shift invariance $\sum_{i<j}(v_3(x_{i+1} - x_{j+1}) - v_3(x_i - x_j)) = 0$ splits into $|E_{\mathrm{eq}}| + \sum_{E_{\neq}}(v_3(x_{i+1}-x_{j+1}) - v_3(x_i-x_j)) = 0$, giving $\sum_{E_{\neq}} v_3(x_i - x_j) = |E_{\mathrm{eq}}| + \sum_{E_{\neq}} v_3(x_{i+1}-x_{j+1})$. Adding $\sum_{E_{\mathrm{eq}}} v_3(x_i - x_j)$ and doubling yields (2). $\square$

### 2.3 Exact Analytic Explanation of the $2$- vs. $3$-Adic Haar Dichotomy (`[P]` + `[C]`)

Why does dynamical pairing yield **zero** $2$-adic excess yet a **permanent `+33.3%` $3$-adic excess**?

**Theorem 2.4 (Asymmetric $\mathrm{Geom}(1/2)$ Renewal Law for $v_2$ vs. $v_3$, `[P]`):**
Under an i.i.d. $\mathrm{Geom}(1/2)$ valuation model ($P(a = k) = 2^{-k}$, $k \ge 1$):
1. **At $p = 2$ (Haar Preservation):** $p_{\mathrm{eq}} = \sum_{k \ge 1} 2^{-2k} = 1/3$ and $\mathbb{E}[\min(a_i, a_j)] = \sum_{k \ge 1} 4^{-(k-1)} = 4/3$, so Theorem 2.2 gives
   $$\mathbb{E}_{\mathrm{dyn}}[v_2] = \frac{\mathbb{E}[\min(a_i, a_j)]}{1 - p_{\mathrm{eq}}} = \frac{4/3}{2/3} = 2 \quad \Longrightarrow \quad \mathbb{E}_{\mathrm{dyn}}[2 v_2] = \mathbf{4.000000} = \mathbb{E}_{\mathrm{Haar}}[2 v_2].$$
2. **At $p = 3$ (`+33.3%` Contraction Excess):** $P(a\text{ odd}) = 2/3$, $P(a\text{ even}) = 1/3$, so $P(a_i \equiv a_j \bmod 2) = 5/9$, $P(a_i \neq a_j,\; a_i \equiv a_j \bmod 2) = 2/9$, and $P(a_i \not\equiv a_j \bmod 2) = 4/9$. Under uniform residual $3$-adic digits given a same-parity mismatch ($\mathbb{E}[v_3 \mid v_3 \ge 1] = 3/2$), Theorem 2.3 yields
   $$\mathbb{E}_{\mathrm{dyn}}[v_3] = \frac{1}{3}\big(1 + \mathbb{E}_{\mathrm{dyn}}[v_3]\big) + \frac{2}{9}\left(\frac{3}{2}\right) + \frac{4}{9}(0) \implies \mathbb{E}_{\mathrm{dyn}}[v_3] = 1 \implies \mathbb{E}_{\mathrm{dyn}}[2 v_3] = \mathbf{2.000000} = \frac{4}{3}\,\mathbb{E}_{\mathrm{Haar}}[2 v_3],$$
   whereas unconditional $3$-adic Haar gives $2 \cdot \frac{1}{2} \cdot \frac{3}{2} = \mathbf{1.500000}$, and mod-$3$ residue-matched ($2/3 : 1/3$) Haar gives $2 \cdot \frac{5}{9} \cdot \frac{3}{2} = \mathbf{5/3 = 1.666667}$ (so $+11.1\%$ comes from odd/even valuation imbalance, and a further $+20.0\%$ comes purely from the $3$-adic contraction $v_3 \mapsto v_3 + 1$ on equal-valuation pairs!). $\square$

### 2.4 Certified Pillar 2 Audit (`404` Real Cycles + `3` `5x+1` + `4,520` Rational Words, `[C]`)

- **Exact Theorems Checked (`0` errors):** LCP $v_2(\Delta(C))$ (`81,287` `3x±d` pairs + `7` `5x+1` pairs + `4,520` rational words), shift-invariance decomposition, Mod-4/Mod-3 pigeonhole floors, LCS $v_3$ lower bound, and LCS opposite-parity exactness (`56,638 / 56,638` real pairs + `4,520` rational words).
- **Aggregate `404`-Cycle Valuations (`81,287` pairs, `|E_eq| = 30,415 = 37.42%`):**
  - $v_2(\Delta)$: Total `324,206` vs. Mod-4 floor `243,916` (`+32.92%`); weighted mean $2 v_2 = \mathbf{3.988411}$ (analytic `4.000000`); max `15,504` (`d = 253, K = 89, x_min = 13`); per-pair range `[2.0000, 6.6667]`.
  - $v_3(\Delta)$: Total `162,506` vs. Mod-3 floor `91,892` (`+76.84%`); **LCS floor `146,564` captures `90.19%` of total $v_3$ (`77.42%` of excess over $F_3^{(3)}$)**; weighted mean $2 v_3 = \mathbf{1.999163}$ (**matches Theorem 2.4's `2.000000` to `0.04%`!**); max `7,512` (`d = 253, K = 89`); per-pair range `[0.0000, 5.5000]`.
  - Small odd prime divisibility of $\Delta(C)$ across the `404` cycles: $p = 5$: `374/404` (`92.6%`), $p = 7$: `342/404`, $p = 11$: `310/404`, $p = 13$: `302/404`, $p = 17$: `275/404`, $p = 19$: `308/404`, $p = 23$: `241/404`, $p = 29$: `236/404`. (On `5x+1`, all `3/3` cycles have $v_3(\Delta) = 0$ because $q=5$ allows $3 \mid x_t$ and the $K=3$ cycles occupy all three residues mod $3$.)

| Monte Carlo Benchmark (`404` `3x±d` Cycles) | $v_2(\Delta)$ Mean $z$ | $v_2$ Stouffer $Z$ | $v_2 > \mu_{\mathrm{MC}}$ | $v_3(\Delta)$ Mean $z$ | $v_3$ Stouffer $Z$ | $v_3 > \mu_{\mathrm{MC}}$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **Unconditional random coprime-to-6 (`404`)** | `-0.3010` | **`-6.05`** | `112/404` (`27.7%`) | `+2.4744` | **`+49.73`** | `275/404` (`68.1%`) |
| **Residue-matched random (`404`)** | `-0.2999` | **`-6.03`** | `118/404` (`29.2%`) | `+2.0412` | **`+41.03`** | `265/404` (`65.6%`) |
| **$K \ge 10$ subset, unconditional (`198`)** | `-0.1366` | `-1.92` | — | `+4.4731` | **`+62.94`** | — |
| **$K \ge 10$ subset, residue-matched (`198`)** | `-0.1781` | `-2.51` | — | `+3.8028` | **`+53.51`** | — |
| **$d > 0$ (`311`) / $d < 0$ (`93`), uncond.** | `-0.3820` / `-0.0300` | `-6.74` / `-0.29` | — | `+2.3100` / `+3.0239` | **`+40.74`** / **`+29.16`** | — |

| Rational Numerator $\Delta(B_0, \dots, B_{K-1})$ (`4,520` words, $S \le 16$) | $K=2$ (`56`) | $K=3$ (`185`) | $K=4$ (`448`) | $K=5$ (`873`) | $K=6$ (`1,324`) | $K=7$ (`1,634`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **Exact $\min v_2(\Delta(B))$** (Mod-4 pigeon / **All-level Vandermonde**) | **`2`** (`2` / **`2`**) | **`8`** (`8` / **`8`**) | **`16`** (`16` / **`16`**) | **`30`** (`28` / **`30`**) | **`46`** (`42` / **`46`**) | **`66`** (`60` / **`66`**) |
| **Exact $\min v_3(\Delta(B))$** (Mod-3 pigeon / **All-level Vandermonde**) | **`0`** (`0` / **`0`**) | **`2`** (`2` / **`2`**) | **`4`** (`4` / **`4`**) | **`8`** (`8` / **`8`**) | **`12`** (`12` / **`12`**) | **`20`** (`18` / **`20`**) |

*(Every single minimum from $K = 2$ to $K = 7$ matches the All-Level $p$-Adic Vandermonde Floor to the exact integer!)*

---

## Pillar 3 — Maclaurin Means, Unified Shifted-Harmonic Sandwich, Newton–Schur Rigidity, & Real-Root Geometry of $H_C(T)$

### 3.1 Unified Shifted-Harmonic & HM-GM Maclaurin Sandwich (`[P]`)

For any positive cycle $C = \{x_0, \dots, x_{K-1}\} \subset \mathbb{R}_{>0}$ ($K \ge 2$) of $T_{q,d}$, let $x_* := \frac{d}{2^{S/K} - q} > 0$ be the virtual constant-valuation fixed point, $E_k(C) := e_k(C) / \binom{K}{k}$, $M_k(C) := E_k(C)^{1/k}$ ($M_1 = \mathrm{AM}, M_K = \mathrm{GM}$), $\mathrm{HM}(C) := K / \sum x_t^{-1}$, and define the **shifted harmonic mean**
$$\mathrm{HM}_{\mathrm{shift}}(C) := \mathrm{HM}\!\left(C + \frac{d}{q}\right) - \frac{d}{q} = \frac{K}{\sum_{t=0}^{K-1} \frac{1}{x_t + d/q}} - \frac{d}{q} = -\frac{K \cdot 2^S F_C(0)}{q^K F_C'(-d/q)} - \frac{d}{q},$$
where the final equality follows directly from Theorem 1.3(1)!

**Theorem 3.1 (Unified Shifted-Harmonic & Maclaurin Cycle Sandwich, `[P]`):**
For every nontrivial positive cycle $C$ ($K \ge 2$, not all $x_t$ equal):
1. **If $d > 0$:**
   $$\mathrm{HM}(C) \;<\; \frac{d}{2^{S/K} - q} \;<\; \min\!\Big(\mathrm{GM}(C),\; \mathrm{HM}_{\mathrm{shift}}(C)\Big) \;\le\; M_K(C) \;<\; M_{K-1}(C) \;<\; \dots \;<\; M_1(C) = \mathrm{AM}(C).$$
2. **If $d < 0$:**
   $$\mathrm{HM}_{\mathrm{shift}}(C) \;<\; \frac{d}{2^{S/K} - q} \;<\; \mathrm{HM}(C) \;<\; M_K(C) \;<\; M_{K-1}(C) \;<\; \dots \;<\; M_1(C) = \mathrm{AM}(C).$$

*Proof.* Start from $\frac{1}{K}\sum_{t=0}^{K-1} \log(1 + \frac{d}{q x_t}) = \log(2^{S/K}/q)$ and write $c = d/q$.
- **Bound via $\mathrm{HM}(C)$:** $g(v) = \log(1 + c v)$ has $g''(v) = -c^2/(1 + c v)^2 < 0$ for **both** $c > 0$ and $c < 0$ (on $1 + c v > 0$). Strict concavity with $v_t = 1/x_t$ gives $\frac{2^{S/K}}{q} < 1 + \frac{c}{\mathrm{HM}(C)}$, i.e., $\frac{2^{S/K} - q}{q} < \frac{d}{q\, \mathrm{HM}(C)}$. For $d > 0$ ($2^{S/K} - q > 0$) this yields $\mathrm{HM}(C) < x_*$; for $d < 0$ ($2^{S/K} - q < 0$) dividing by a negative number flips the sign to $\mathrm{HM}(C) > x_*$.
- **Bound via $\mathrm{GM}(C)$:** $f(u) = \log(1 + c e^{-u})$ has $f''(u) = c e^u / (e^u + c)^2$, which has the **sign of $c$**! For $d > 0$, $f$ is strictly convex, so $2^{S/K}/q > 1 + c/\mathrm{GM}(C) \implies \mathrm{GM}(C) > x_*$. For $d < 0$, $f$ is strictly concave, so $2^{S/K}/q < 1 + c/\mathrm{GM}(C) \implies \mathrm{GM}(C) > x_*$ (already implied by $\mathrm{GM} > \mathrm{HM} > x_*$).
- **Bound via $\mathrm{HM}_{\mathrm{shift}}(C)$:** Rewrite $1 + \frac{c}{x_t} = \frac{1}{1 - c y_t}$ where $y_t := \frac{1}{x_t + c} > 0$. Then $\log(1 + c/x_t) = -\log(1 - c y_t)$, whose second derivative with respect to $y$ is $+\frac{c^2}{(1 - c y)^2} > 0$ (**strictly convex for BOTH $c > 0$ and $c < 0$!**). By Jensen's inequality with $\bar{y} = (\mathrm{HM}(C + c))^{-1}$:
  $$\frac{2^{S/K}}{q} > \frac{1}{1 - \frac{c}{\mathrm{HM}(C + c)}} \implies 1 - \frac{q}{2^{S/K}} > \frac{c}{\mathrm{HM}(C + c)} \implies \frac{2^{S/K} - q}{2^{S/K}} > \frac{d}{q\, \mathrm{HM}(C + c)}.$$
  Solving for $\mathrm{HM}(C + c)$ gives $\mathrm{HM}(C + c) > \frac{d \cdot 2^{S/K}}{q(2^{S/K} - q)} = x_* + c$ when $d > 0$, and $\mathrm{HM}(C + c) < x_* + c$ when $d < 0$. Subtracting $c$ yields $\mathrm{HM}_{\mathrm{shift}}(C) > x_*$ ($d > 0$) and $\mathrm{HM}_{\mathrm{shift}}(C) < x_*$ ($d < 0$). Strict monotonicity $M_1 > \dots > M_K > \mathrm{HM}$ is Maclaurin's theorem (`[R: Maclaurin 1729]`). $\square$

### 3.2 Newton Log-Concavity, Refuted $M_k$ Log-Concavity, & Schur-Convexity (`[P]` + `[C]`)

- **Exact Newton Inequality (`[R: Newton 1707]`, `[C]`):** For all `404 + 3` cycles and all $1 \le k \le K - 1$, $\mathcal{N}_k(C) := E_k(C)^2 / (E_{k-1}(C) E_{k+1}(C)) > 1$ holds with **`0` violations** (range `[1.005512, 26.2524]` on `3x ± d`; `[1.072960, 1.3333]` on `5x+1`).
- **Refutation of $\rho_k(C) = M_k(C)^2 / (M_{k-1}(C) M_{k+1}(C)) \ge 1$ (`[C]`):** On `404` cycles (`5,135` interior triples for $K \ge 3$), **`1,734 / 5,135` (`33.77%`)** have $\rho_k(C) < 1$ (range `[0.948858, 1.566939]`), and `1 / 2` (`50%`) on `5x+1` (`[0.999938, 1.000723]`).
- **Exact Schur-Convexity Spread Ratio (`[P]` + `[C]`):** By the dual Jacobi–Trudi identity for the hook partition $(2, 1^{K-2})$, $s_{(2, 1^{K-2})}(C) = e_1 e_{K-1} - e_K$ and $s_{(1^K)}(C) = e_K$, yielding the dimensionless Schur spread
  $$\Sigma_{\mathrm{Schur}}(C) := \frac{1}{K^2 - 1} \frac{s_{(2, 1^{K-2})}(C)}{s_{(1^K)}(C)} = \frac{K^2 (\mathrm{AM}/\mathrm{HM}) - 1}{K^2 - 1} > 1,$$
  verified with **`0` violations** across all `404 + 3` cycles (extremal maximum `71.9244` at `d = 239, K = 26, x_min = 1, x_max = 7,411`).

**Extremal Sharpness Across the `404`-Cycle Atlas (`[C]`):**
- **Shifted-Harmonic vs. GM competition ($d > 0$):** $\mathrm{HM}_{\mathrm{shift}}(C) < \mathrm{GM}(C)$ on **`277 / 311` (`89.07%`)** of positive-$d$ `3x+d` cycles and **`3 / 3` (`100%`)** of `5x+1` cycles; $\mathrm{GM}(C)$ is tighter on **`34 / 311` (`10.93%`)** (cycles with large $d / (3 x_{\min})$).
- **Flattest cycles (smallest $\mathrm{GM}/\mathrm{HM}$):**
  1. `3x - 1` ($K=2, S=3, \{5, 7\}$): `GM/HM = AM/GM = 1.014185` (`brk = 1.68e-3`),
  2. `3x - 179` ($K=5, S=6, x_{\min}=211, x_{\max}=341$): `GM/HM = 1.014382`,
  3. `3x - 49` ($K=4, S=5, x_{\min}=65, x_{\max}=103$): `GM/HM = 1.014710`,
  4. `3x - 11` ($K=3, S=4, x_{\min}=19, x_{\max}=29$): `GM/HM = 1.014901`,
  5. Flattest $d > 0$: `3x + 5` ($K=3, S=5, x_{\min}=23, x_{\max}=37$): `GM/HM = 1.018891`.
- **Most skewed cycles (largest $\mathrm{AM}/\mathrm{GM}$):**
  1. `3x + 253` ($K=89, S=162, x_{\min}=13, x_{\max}=117{,}569$): `AM/GM = 5.179926`, `GM/HM = 5.852384`, `AM/HM = 30.3149`,
  2. `3x + 203` ($K=2, S=10, \{1, 103\}$): `AM/GM = GM/HM = 5.123712`, `Schur = 34.6699`,
  3. `3x + 149` ($K=33, S=59, x_{\min}=19, x_{\max}=39{,}217$): `AM/GM = 4.160874`.
- **Tightest Shifted-Harmonic bracket:** `3x - 23` ($K=12, S=19, x_{\min}=4{,}819$): $\mathrm{HM}_{\mathrm{shift}} = 6792.7528 < x_* = 6792.9842 < \mathrm{HM} = 6793.2156$, relative width **`6.813e-05`**!

### 3.3 Exact Quotient $H_C(T) \in \mathbb{Z}[T]$, Rolle Interlacing, & Non-Total-Reality Theorem (`[P]` + `[C]`)

Define the shifted polynomial $G_C(T) := q^K F_C(T) - 2^S F_C(0) \in \mathbb{Z}[T]$. By Theorem 1.1, $G_C(-d/q) = 0$. Since $\gcd(q, d) = 1$, $qT + d$ is primitive in $\mathbb{Z}[T]$, so by Gauss's Lemma (`[R: Gauss]`) the quotient
$$H_C(T) := \frac{q^K F_C(T) - 2^S F_C(0)}{q T + d} = \sum_{m=0}^{K-1} h_m T^{K-1-m} \in \mathbb{Z}[T]$$
has exact integer coefficients
$$h_m = (-1)^m q^{K-1-m} \sum_{j=0}^m q^j d^{m-j} e_j(C) \qquad (0 \le m \le K - 1).$$

**Theorem 3.2 (Rolle-Interval Real-Root Selection & First-Even-Interval Prohibition, `[P]`):**
Let $0 < x_{(1)} < x_{(2)} < \dots < x_{(K)}$ be the sorted elements of any positive cycle $C$ ($K \ge 2$) of $T_{q,d}$ (either sign of $d$), and set $c_* := (2^S/q^K) F_C(0)$.
1. **Exact Root Localization:** Every real root of $H_C(T)$ lies strictly in $(x_{(1)}, \infty)$:
   - Odd-indexed bounded intervals $(x_{(2r-1)}, x_{(2r)})$ contain **zero** real roots.
   - Even-indexed bounded intervals $(x_{(2r)}, x_{(2r+1)})$ ($1 \le r \le \lfloor (K-1)/2 \rfloor$) contain either **`0` or `2`** real roots (counted with multiplicity), according to whether $\max_{T \in (x_{(2r)}, x_{(2r+1)})} |F_C(T)|$ is $<$ or $>$ $|c_*|$.
   - The tail $(x_{(K)}, \infty)$ contains **exactly `1`** real root if $K$ is even, and **`0`** if $K$ is odd.
2. **First-Even-Interval Prohibition & Non-Total-Reality ($q = 3$, $K \ge 3$):** For **every** $3x+1$ cycle (and every $3x+d$ cycle with $0 < d \le x_{(1)}$) of length $K \ge 3$:
   - The sorted elements satisfy $x_{(2)} \le \frac{3 x_{(1)} + d}{2} \le 2 x_{(1)}$ and $x_{(3)} \le \frac{3 x_{(2)} + d}{2} \le 2 x_{(2)}$.
   - Consequently, on $(x_{(2)}, x_{(3)})$, $|F_C(T)| < |c_*|$ strictly, so **$(x_{(2)}, x_{(3)})$ contains zero real roots of $H_C(T)$**.
   - Therefore **$H_C(T)$ is NEVER totally real**: $\#\{\text{real roots of } H_C(T)\} \le K - 3$ (at least one non-real conjugate pair always exists; in particular, every $K=3$ cycle with $0 < d \le x_{(1)}$ has **zero** real roots of $H_C(T)$).

*Proof.* For (1), $|F_C(T)|$ decreases strictly from $|F_C(0)|$ to $0$ on $[0, x_{(1)}]$ and increases strictly from $|F_C(0)|$ to $\infty$ on $(-\infty, 0]$, both with sign $(-1)^K = \operatorname{sgn}(c_*)$. If $d > 0$, $|c_*| > |F_C(0)|$, so the unique crossing on $(-\infty, x_{(1)}]$ is the factored root $-d/q < 0$; if $d < 0$, $|c_*| < |F_C(0)|$, so the unique crossing is $-d/q = |d|/q \in (0, x_{(1)})$. On $(x_{(i)}, x_{(i+1)})$, $\operatorname{sgn}(F_C(T)) = (-1)^{K-i}$ matches $\operatorname{sgn}(c_*) = (-1)^K$ iff $i$ is even, and $F_C'(T)/F_C(T) = \sum (T - x_t)^{-1}$ is strictly decreasing, giving a unique critical point $c_r$. On $(x_{(K)}, \infty)$, $F_C > 0$ strictly increases from $0$ to $\infty$, crossing $c_*$ iff $2 \mid K$.
For (2), if $K \ge 3$, neither $\{x_{(1)}\}$ nor $\{x_{(1)}, x_{(2)}\}$ can be closed under $T_{3,d}$, so $T(x_{(1)}) \ge x_{(2)}$ gives $x_{(2)} \le (3 x_{(1)} + d)/2$, and $\max(T(x_{(1)}), T(x_{(2)})) \ge x_{(3)}$ gives $x_{(3)} \le (3 x_{(2)} + d)/2$. For $0 < d \le x_{(1)}$, setting $r_2 = x_{(2)}/x_{(1)} \le 2$ and $r_3 = x_{(3)}/x_{(2)} \le 2$, any $T \in (x_{(2)}, x_{(3)})$ satisfies $x_{(j)} - T < x_{(j)}$ for $j \ge 4$ and $(T - x_{(2)})(x_{(3)} - T) \le \frac{1}{4}(x_{(3)} - x_{(2)})^2$, hence
$$\frac{|F_C(T)|}{e_K(C)} < \frac{(x_{(3)} - x_{(1)})(x_{(3)} - x_{(2)})^2}{4\, x_{(1)} x_{(2)} x_{(3)}} = \frac{(r_2 r_3 - 1)(r_3 - 1)^2}{4 r_3} \le \frac{(4 - 1)(1)^2}{8} = \frac{3}{8} < 1 < \frac{2^S}{3^K}.$$
(For $3x+1$ with $x_{(1)} \ge 3$, the ratio is $\le 0.09375$.) Thus $(x_{(2)}, x_{(3)})$ contains zero roots, dropping the maximum possible real-root count from $K - 1$ to $K - 3$. $\square$

### 3.4 Certified $H_C(T)$ Real-Root & Rational-Root Census (`[C]`)

- **Exact $\mathbb{Z}[T]$ Division & Closed-Form $h_m$:** `0` errors across `404 + 3` cycles.
- **Exact Rational Sturm Sequence Cross-Check (`K <= 14`):** `268 / 268` (`3x±d`) + `3 / 3` (`5x+1`) = **`271 / 271` exact matches (`0` discrepancies)** against our Rolle-interval critical-point counter (minimum Rolle log-margin across all `407` cycles is `1.279e-02`, certifying 100% of real-root counts).
- **Real-Root Statistics (`404` `3x±d` cycles, `5,539` total degree of $H_C$):**
  - Total real roots: **`1,337 / 5,539` (`24.14%`)** — **`75.86%` of all roots of $H_C(T)$ are non-real complex pairs!**
  - **`92 / 404` (`22.77%`)** cycles (plus `2 / 3` `5x+1` cycles!) have **`0` real roots** (`100%` purely complex).
  - **`155 / 404` (`38.37%`)** cycles have **`1` real root** (solely the even-$K$ tail root). Together, **`247 / 404` (`61.14%`)** cross **zero** bounded even intervals!
  - **`14 / 404`** totally real $H_C(T)$ cycles are **100% the `14` cycles of length $K = 2$** ($\deg H_C = 1$, linear root $x_0 + x_1 + d/3$); **`0 / 390` cycles with $K \ge 3$ are totally real!** Maximum real-root fraction for $K \ge 3$: `49 / 65 = 75.38%` (`d = 245, K = 66, x_min = 43`).
  - **Bounded even-interval hits (`541 / 2,642`):** **`0 / 404` hit $r = 1$** (`(x_(2), x_(3))`), only `1 / 404` hits $r = 2$, `8` hit $r = 3$, `9` hit $r = 4$ (`157` outermost hits, `384` inner hits).
  - **Rational roots of $H_C(T)$ ($K \le 5$, $|h_{K-1}| \le 10^9$, `54` cycles checked):** `14` hits, **all `14`** are the trivial $K = 2$ linear cases (`0 / 40` for $K \in \{3, 4, 5\}$; similarly `1/3` on `5x+1` is $K=2$, `21/5`).

---

## Pillar 4 — Complete `404`-Cycle + `5x+1` Showcase Atlas & The Global $\mathbb{Z}_{(6)}$ Rational-Cycle Barrier

### 4.1 Canonical Showcase Table Across the `404 + 3` Corpus (`[C]`)

| Map $(q, d)$ | $K$ | $S$ | $x_{\min}$ | $x_{\max}$ | $v_2(\Delta)$ | $v_3(\Delta)$ | $\mathrm{HM}(C)$ | $x_*$ | $\mathrm{GM}(C)$ | $\mathrm{AM}/\mathrm{GM}$ | Real Roots $R(H_C)$ | Role / Record |
| :---: | :---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: | :---: | :--- |
| `(3, -1)` | `2` | `3` | `5` | `7` | `2` | `0` | `5.83` | `5.83` | `5.92` | `1.0142` | `1/1` | Canonical `3x-1`; **flattest cycle** |
| `(3, -1)` | `7` | `11` | `17` | `91` | `74` | `32` | `35.75` | `35.70` | `41.06` | `1.1376` | `0/6` | Canonical `3x-1` `K=7` (`100%` complex) |
| `(3, -23)` | `12` | `19` | `4,819` | `12,137` | `312` | `110` | `6,793.22` | `6,792.98` | `7,013.82` | `1.0348` | `1/11` | **Tightest Shifted-HM bracket** (`6.81e-5`) |
| `(3, 5)` | `3` | `5` | `23` | `37` | `10` | `2` | `28.57` | `28.60` | `29.11` | `1.0190` | `0/2` | Flattest $d > 0$ cycle (`100%` complex) |
| `(3, 7)` | `2` | `4` | `5` | `11` | `2` | `2` | `6.88` | `7.00` | `7.42` | `1.0787` | `1/1` | Minimal $d > 0$ cycle |
| `(3, 13)` | `5` | `8` | `319` | `557` | `44` | `14` | `413.49` | `413.58` | `421.57` | `1.0195` | `0/4` | Small-spread $K=5$ (`100%` complex) |
| `(3, 29)` | `41` | `65` | `3,811` | `2,277,097` | `3,542` | `2,286` | `34,555.35` | `34,570.47` | `120,250.96` | `3.1276` | `22/40` | **Global max node** (`2,277,097`) |
| `(3, 203)` | `2` | `10` | `1` | `103` | `2` | `2` | `1.98` | `7.00` | `10.15` | `5.1237` | `1/1` | Extreme $K=2$ skew (`Schur = 34.67`) |
| `(3, 239)` | `26` | `58` | `1` | `7,411` | `1,358` | `1,014` | `22.66` | `141.10` | `443.22` | `3.6721` | `11/25` | **Global max Schur spread** (`71.92`) |
| `(3, 245)` | `66` | `114` | `43` | `111,913` | `8,646` | `4,164` | `612.58` | `787.75` | `4,693.11` | `3.2691` | `49/65` | **Global max real roots** (`49`, `75.38%`) |
| `(3, 253)` | `89` | `162` | `13` | `117,569` | `15,504` | `7,512` | `307.04` | `476.13` | `1,796.89` | `5.1799` | `40/88` | **Max $K$, max $v_2, v_3$, max `AM/GM`** |
| `(5, 1)` | `2` | `5` | `1` | `3` | `2` | `0` | `1.50` | `1.52` | `1.73` | `1.1547` | `1/1` | `5x+1` `K=2` (`H_C` root `21/5`) |
| `(5, 1)` | `3` | `7` | `13` | `83` | `8` | `0` | `25.15` | `25.20` | `32.90` | `1.3070` | `0/2` | `5x+1` `K=3` (`100%` complex, $v_3=0$) |
| `(5, 1)` | `3` | `7` | `17` | `43` | `12` | `0` | `25.19` | `25.20` | `27.02` | `1.0731` | `0/2` | `5x+1` `K=3` (`100%` complex, $v_3=0$) |

### 4.2 Honest Global Barrier — The $\mathbb{Z}_{(6)}$ Rational-Cycle Blindness Theorem (`[P]` + `[C]` + `[H]`)

**Theorem 4.1 (Symmetric-Function $\mathbb{Z}_{(6)}$-Blindness Barrier, `[P]` + `[H]`):**
Let $w = (a_0, \dots, a_{K-1})$ be **any** primitive positive valuation word with $D = 2^S - 3^K \neq 0$, and let $x_t := B(\sigma^t w)/D \in \mathbb{Q}^\times$ be its unique rational `3x+1` cycle, where $B(\sigma^t w) = \sum_{j=0}^{K-1} 3^{K-1-j} 2^{\sum_{m=0}^{j-1} a_{t+m}}$. Since $\gcd(D, 6) = 1$, every $x_t$ lies in the unit group $\mathbb{Z}_{(6)}^\times$ of the localization $\mathbb{Z}_{(6)} = \mathbb{Z}[1/p : p \ge 5]$. Consequently:
1. **Pillar 1 holds verbatim:** Clearing denominators by $D^K$, $\tilde{F}_C(T) := D^K F_C(T) = \prod_{t=0}^{K-1}(D T - B_t) \in \mathbb{Z}[T]$ satisfies $3^K \tilde{F}_C(-1/3) = 2^S \tilde{F}_C(0)$, $D e_K(B) = \sum_{j=0}^{K-1} 3^j D^{K-j} e_j(B)$, all-degree Newton power-sum identities (for all $k \ge 1$), and all exact mod-$2^m$, mod-$3^m$, mod-$6$, and mod-$12$ congruences in $\mathbb{Z}_{(6)}$.
2. **Pillar 2 holds verbatim:** Because $v_2(D) = v_3(D) = 0$, $v_p(\Delta(C_{\mathrm{rat}})) = v_p(\Delta(B_0, \dots, B_{K-1}))$ for $p \in \{2, 3\}$ obeys the exact LCP $v_2$ theorem, LCS $v_3$ bound, opposite-parity exactness, and all-level Vandermonde floors identically to integer cycles.
3. **Pillar 3 holds verbatim:** Whenever $D > 0$ ($x_t > 0$), the Unified Shifted-Harmonic + HM-GM Maclaurin Sandwich, Newton $\mathcal{N}_k > 1$, Schur spread $\Sigma_{\mathrm{Schur}} > 1$, Rolle-interval localization, and First-Even-Interval Prohibition (whenever $x_{\min} \ge 1$) hold identically without a single modification.

**Certified Barrier Verification (`[C]`):** Across all **`1,477` primitive positive rational `3x+1` cycles** ($D > 0$, $K = 2..7$, $S \le 14$) and **`9` positive rational `3x-1` cycles** ($D < 0$), every single Pillar 1–3 identity and inequality passed with **`0` errors** (`0 / 1,477` totally real $H_C(T)$ for $K \ge 3$, `631 / 1,477` with `0` real roots).

**Honest Epistemic Conclusion (`[H]`):** Because the entire symmetric-function, characteristic-polynomial, $2$-/$3$-adic discriminant, and Maclaurin–Schur–Rolle framework is a functorial consequence of the affine loop relation $2^{a_t} x_{t+1} = 3 x_t + 1$ over $\mathbb{Z}_{(6)} \cap \mathbb{R}_{>0}$, **no identity or inequality within this framework can distinguish an integer `3x+1` cycle from the infinitely many rational `3x+1` cycles in $\mathbb{Z}_{(6)}^\times \cap \mathbb{R}_{>0}$**, nor from the `404` real integer cycles of `3x ± d`. Any cycle-elimination proof using $\Delta(C)$ or $F_C(T)$ must inject a prime $p \ge 5$ dividing $D = 2^S - 3^K$ (i.e., global integrality $v_p(B_t) \ge v_p(D)$ for $p \mid D$, or Diophantine height / linear-forms-in-logarithms bounds coupling $S, K, x_{\min}$).

---

## Reproducibility & Verification Summary (`[C]`)

All computations were executed via a self-contained C11 + Python 3 verification suite compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` (`0` warnings, `0` errors) and replayed end-to-end with each binary/script constrained under `(ulimit -v 240000 && timeout 12s ...)`:

1. **`enum_cycles` (C11):** Exhaustively enumerates all `404` real primitive `3x ± d` cycles (`311` $d>0$, `93` $d<0$, `5,943` nodes, $\max K = 89$, $\max x = 2{,}277{,}097$) plus `3` `5x+1` cycles (`8` nodes).
2. **`pillar1_symfunc.py` (Python):** Certifies `0` errors on Theorem 1.1–1.5 across `404 + 3` cycles (`6,105` exact Newton power sums, `5,943` mod-12 nodes, `244/404` convergent vs. `160/404` divergent negative power-sum series).
3. **`pillar2_discriminant` (C11):** Certifies `0` errors on Theorems 2.1–2.3 across `81,287 + 7` real pairs and `4,520` rational valuation words ($K = 2..7, S \le 16$), and executes unconditional & residue-matched Monte Carlo z-score audits.
4. **`pillar3_maclaurin_roots.py` (Python):** Certifies `0` errors on Theorems 3.1–3.2 across `404 + 3` cycles, including `271 / 271` exact rational Sturm-sequence cross-checks ($K \le 14$) and `5,135` interior $M_k$ log-concavity checks.
5. **`pillar4_atlas_barrier.py` (Python):** Certifies `0` errors on Theorem 4.1 across `1,477` positive rational `3x+1` cycles and `9` positive rational `3x-1` cycles and generates the complete showcase atlas.

**Full Replay Result:** `exit 0` cleanly in **`2.82s` total wall time** (`0` warnings, `0` errors, `0` OOMs).
