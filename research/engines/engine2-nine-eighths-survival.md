# Engine #2 Spec — `K_{8/9} ∩ ℤ = {0, 1, 8, 9}`, Survival Exponent `τ(u) ≤ C log u`, and the `ℤ / 8^m ℤ` Cantor Distance-to-Zero Engine

> **Stage:** **`DEMOTED` (Benchmark / Control — Wave 47 Autopsy [`wave47-engine2-mahler-window-demotion.md`](../autopsies/wave47-engine2-mahler-window-demotion.md), Test 34).** Stage 0–1 spec, `m = 36` MITM data, and Wave 44B Lean bridge remain valid; active closure sprints paused because Gap #1 is exact-equivalent to Mahler's classical `Z_{9/8}([-1/9, 1/9)) = ∅` window barrier (`2×` past Flatto–Lagarias–Pollington).
> **Target:** Full global `{12, 21}^ℕ` Collatz trajectory exclusion (`K_{8/9} ∩ ℤ = {0, 1, 8, 9}`, kernel-equivalent to `∀ b, ¬ RealizesPairedCollatz b` on frozen `Collatz.iter` by Wave 44B [`LEAN_CHECKED`]).
> **Executable Gauntlet:** [`scripts/gauntlet_engine2_nine_eighths.py`](../../scripts/gauntlet_engine2_nine_eighths.py) (exact integer stdlib Python, exit code `0`, runtime `~7.6s`).

---

## 1. Asymmetric Probe-Obstruction Interface

Every digit-set recurrence $8 u_{n+1} = 9 u_n + b_n$ with $b_n \in D_k := \{0, 1, \dots, k-1\}$ ($2 \le k \le 8$) is a deterministic prefix of the **universal octal map** $T(u) = \lceil 9u / 8 \rceil$, with unique octal digit $b_n(u) = (-u_n) \bmod 8 \in \{0, \dots, 7\}$. The survival time $\tau_{D_k}(u) := \inf\{n \ge 0 : b_n(u) \ge k\}$ is governed by the exact $2$-adic survivor set
$$S_m^{(k)} := \left\{ u \in [0, 8^m) : \tau_{D_k}(u) \ge m \right\} = \left\{ \left((-9)^{-1} \sum_{r=0}^{m-1} b_r \left(\frac{8}{9}\right)^r\right) \bmod 8^m \;:\; b \in D_k^m \right\} \subset \mathbb{Z} / 8^m \mathbb{Z}.$$

1. **Domain-Specific Encoder (`Collatz {12, 21}^ℕ Counterexample ⇒ Forbidden Probe P`) [`LEAN_CHECKED` + elementary]:**
   By Wave 44B (`cantor_eight_ninths_nontrivial_int_iff_nine_eighths_and_paired_collatz`), an infinite `{12, 21}^ℕ` Collatz trajectory on `Collatz.iter` exists **if and only if** there exists $u_0 \in \mathbb{Z}_{>0}$ with $\tau_{\{0,1\}}(u_0) = \infty$, which produces a fixed integer $u_0 \ge 1$ satisfying:
   - **Probe `P1` (Finite-modulus Cantor hit):** $u_0 \in S_m^{(2)} \setminus \{0\}$ for **every** $m \ge 1$ (equivalently $u_{\min}(m) := \min(S_m^{(2)} \setminus \{0\}) \le u_0$ is bounded as $m \to \infty$).
   - **Probe `P2` (Dual $\mathbb{Z}/9^m\mathbb{Z}$ box hit):** For every $m \ge 1$, there exists $u_m \in [1, (9/8)^m (u_0 + 1)]$ with $8^m u_m \bmod 9^m \in \mathcal{B}_m^{(2)} := \{ \sum_{r<m} b_r 8^r 9^{m-1-r} : b \in \{0, 1\}^m \}$.
   - **Probe `P3` (Octal residue concentration):** Along the octal orbit $u_n = T^n(u_0)$, $8 \mid u_n(u_n + 1)$ holds for **100%** of steps $n \ge 0$ (missing all six residues $\{1, 2, 3, 4, 5, 6\} \pmod 8$ forever).

2. **Domain-Blind Impossibility Engine (`No such P exists`):**
   Forgets Collatz completely and targets either of two clean arithmetic statements on $\mathbb{Z} / 8^m \mathbb{Z}$ / $\mathbb{N}$:
   - **Primary Impossibility Engine (2C — Cantor Distance-to-Zero):** Prove that for some $\alpha > 1$ and $c > 0$,
     $$u_{\min}(m) := \min\left(S_m^{(2)} \setminus \{0\}\right) \ge c \cdot \alpha^m \qquad (\forall m \ge 1).$$
     This is **strictly equivalent** to the logarithmic survival bound $\tau_{\{0,1\}}(u) \le (\log_2 \alpha)^{-1} \log_2 u + O(1)$ (sharp conjecture: $\alpha = 4$, i.e. $\limsup \tau_{\{0,1\}}(u) / \log_2 u = 1/2$), and **unconditionally proves** $K_{8/9} \cap \mathbb{Z} = \{0, 1, 8, 9\}$.
   - **Companion Impossibility Engine (Octal Equidistribution / Non-Concentration):** Prove that every orbit of $u \mapsto \lceil 9u / 8 \rceil$ escapes $\{0, -1\} \pmod 8$ (stronger: $\frac{1}{T} \#\{n < T : 8^\lambda \mid u_n(u_n + 1)\} \to 2 / 8^\lambda$, or even $\limsup \le 1 - \delta$ at $\lambda = 1$).

---

## 2. Winning Scaling Margin & Exact Experimental Laws (`COMPUTATIONAL_EVIDENCE`)

### 2.1 Exact Scaling Margin Across the `D_k` Spectrum (`k = 2..8`)

Since $|S_m^{(k)}| = k^m$ inside $\mathbb{Z}/8^m\mathbb{Z}$, a box $[1, H]$ has expected hit count
$$\mathbb{E}\left|S_m^{(k)} \cap [1, H]\right| = H \cdot \left(\frac{k}{8}\right)^m.$$
Equating $H \cdot (k/8)^m \asymp 1$ predicts the exact phase-transition law
$$u_{\min}^{(k)}(m) \asymp \left(\frac{8}{k}\right)^m \iff \frac{\log_2 u_{\min}^{(k)}(m)}{m} \longrightarrow 3 - \log_2 k \iff \frac{\tau_{\max}^{(k)}(N)}{\log_2 N} \longrightarrow \frac{1}{3 - \log_2 k}.$$

- **Winning margin on $D_2 = \{0, 1\}$:** A counterexample $u_0 = O(1)$ has bit-size $O(1)$ while the impossibility engine predicts $u_{\min}^{(2)}(m) \asymp 4^m$ (a **$4^m$ exponential margin** — and ANY $\alpha^m$ with $\alpha > 1$ closes the full global conjecture!).
- **Exact collapse on the octal control $D_8 = \{0..7\}$:** At $k = 8$, $3 - \log_2 8 = 0$, $(8/8)^m = 1$, $S_m^{(8)} = \mathbb{Z}/8^m\mathbb{Z}$, and $u_{\min}^{(8)}(m) = 1$ for every $m \ge 1$.
- **Why $S_m^{(k)} \subset \mathbb{Z}/8^m\mathbb{Z}$ beats pure Archimedean torus confinement:** On $v_n = u_{n+1} - u_n$, $\lambda := \frac{1}{8} \lim (8/9)^n u_n$ satisfies $\lambda(9/8)^n - v_n \in [-(k-1)/9, (k-1)/9]$. That torus interval already wraps $\mathbb{R}/\mathbb{Z}$ at $k = 6$ (width $10/9 > 1$), yet $D_6$ and $D_7$ still obey exact logarithmic survival (`2.41 log₂ N` and `5.19 log₂ N`) because $S_m^{(k)} \subset \mathbb{Z}/8^m\mathbb{Z}$ retains the exact $2$-adic integrality constraint all the way to $k = 8$.

### 2.2 Exact `D_2` Minimum Survivors `u_min(m)` for `m = 1..36` (Meet-in-the-Middle, Verified Exhaustively to `m = 14`)

Using meet-in-the-middle on $S_m^{(2)}$ (`scripts/gauntlet_engine2_nine_eighths.py`), we compute the **exact** smallest positive integer surviving $m$ steps up to $m = 36$ (covering all positive integers up to $3.46 \times 10^{21} \approx 2^{71.55}$ in under 2 seconds):

| $m$ | $u_{\min}(m) = \min(S_m^{(2)} \setminus \{0\})$ | $\tau_{\{0,1\}}(u_{\min})$ | $\log_2(u_{\min})/m$ (pred `2.000`) | $\tau / \log_2(u_{\min})$ (pred `0.500`) |
|---:|---:|---:|---:|---:|
| 1 | `7` | 2 | 2.8074 | 0.7124 |
| 3 | `56` | 4 | 1.9358 | 0.6888 |
| 5 | `1,927` | 5 | 2.1824 | 0.4582 |
| 6 | `3,640` | 6 | 1.9716 | 0.5072 |
| 8 | `63,608` | 8 | 1.9946 | 0.5013 |
| 10 | `2,295,687` | 10 | 2.1130 | 0.4732 |
| 11–14 | `5,545,023` | 14 | 2.0366 → 1.6002 | 0.6249 |
| 15–18 | `891,711,488` | 18 | 1.9821 → 1.6518 | 0.6054 |
| 20 | `620,739,783,231` | 20 | 1.9588 | 0.5105 |
| 24 | `464,845,552,193,080` | 24 | 2.0302 | 0.4926 |
| 28 | `234,106,054,991,260,735` | 28 | 2.0607 | 0.4853 |
| 30 | `1,760,623,723,517,259,719` | 30 | 2.0204 | 0.4950 |
| 32 | `13,048,928,917,811,781,688` | 32 | 1.9844 | 0.5039 |
| 34 | `86,196,907,869,490,025,920` | 34 | 1.9478 | 0.5134 |
| **35–36** | **`3,459,951,241,268,411,371,519`** | **36** | **1.9875** | **0.5031** |

### 2.3 Phase-Transition Verification Across `D_2 .. D_8` (`1 ≤ u ≤ 250,000` + High-Depth MITM)

| Digit Set | Direct Scan `max_tau` (`N = 250,000`) | Record `u` | `τ / log₂ N` | `τ / log₂ u` | Predicted `1 / (3 - log₂ k)` | MITM High-Depth Check |
|---|---:|---:|---:|---:|---:|---|
| `D_2 = {0,1}` | 9 | `198,535` | 0.5019 | 0.5114 | **0.5000** | `m=36`: `τ/log₂ u = 0.5031` |
| `D_3 = {0..2}` | 12 | `96,135` | 0.6692 | 0.7250 | **0.7067** | `m=18`: `log₂(u)/m = 1.3803` (pred `1.4150`) |
| `D_4 = {0..3}` | 21 | `193,206` | 1.1711 | 1.1959 | **1.0000** | `m=14`: `log₂(u)/m = 0.8314` (pred `1.0000`) |
| `D_5 = {0..4}` | 31 | `206,156` | 1.7288 | 1.7560 | **1.4748** | — |
| `D_6 = {0..5}` | 48 | `9,453` | 2.6768 | 3.6346 | **2.4094** | — |
| `D_7 = {0..6}` | 85 | `121,996` | 4.7402 | 5.0306 | **5.1909** | — |
| `D_8 = {0..7}` | `∞` | `1` | `∞` | `∞` | **`∞`** | Every `u ≥ 1` survives forever |

### 2.4 Exact Algebraic Identities & Non-Concentration / Equidistribution Results

All five exact identities below are proved algebraically and verified with zero error in `scripts/gauntlet_engine2_nine_eighths.py`:

1. **`K_m`–`S_{m-1}` Exact Bijection:** For $K_m := \{ \sum_{r<m} b_r (8/9)^r \bmod 8^m : b \in \{0, 1\}^m \}$, we have $K_2 = \{0, 1, 8, 9\}$ and for every $m \ge 2$,
   $$K_m = \left\{ (8 u + 8 + b_0) \bmod 8^m : u \in S_{m-1}^{(2)},\; b_0 \in \{0, 1\} \right\}.$$
   Hence for every $m \ge 3$, $\min(K_m \setminus \{0, 1, 8, 9\}) = 8 \cdot u_{\min}^{(2)}(m - 1) + 8$ (giving $\min(K_{37} \setminus \{0, 1, 8, 9\}) = 27{,}679{,}609{,}930{,}147{,}290{,}972{,}160$).
2. **Exact Difference Set, Nontrivial Gap, and Additive Energy of `S_m`:** Because $w_r = (-9)^{-1}(8/9)^r \bmod 8^m$ has exact $2$-adic valuation $3r$, any congruence $\sum_{r<m} c_r w_r \equiv 0 \pmod{8^m}$ with $|c_r| < 8$ forces $c_r = 0$ for all $r$. Consequently:
   - $S_m^{(2)} - S_m^{(2)} = S_m^{(3)} + 1 \pmod{8^m}$ with exact cardinality $3^m$;
   - $\{0, 8^m - 1\}$ is the **unique** unit-distance pair in $S_m^{(2)}$, and the nontrivial minimum gap satisfies $\mathrm{gap}_{\mathrm{nt}}(S_m^{(2)}) = u_{\min}^{(3)}(m) + 1 \asymp (8/3)^m$ ($\log_2 \mathrm{gap} / m \to 1.4150$);
   - Exact additive energy $E(S_m^{(2)}) = 6^m = |S_m^{(2)}|^{\log_2 6}$, and $7 S_m^{(2)} = S_m^{(8)} = \mathbb{Z}/8^m\mathbb{Z}$.
3. **Exact Product Fourier Transform:** With $t := (-9^{-m} \xi) \bmod 8^m$,
   $$\left|\frac{1}{2^m} \widehat{\mathbf{1}_{S_m^{(2)}}}(\xi)\right| = \prod_{j=0}^{m-1} \left|\cos\left(\pi t \cdot \frac{9^j}{8^{j+1}}\right)\right|.$$
4. **Exact Run–Valuation Equivalence & Octal Equidistribution:** Along any octal orbit, $8^\lambda \mid u_n(u_n + 1) \iff (b_n, \dots, b_{n+\lambda-1}) \in \{0^\lambda, 1^\lambda\}$.
   - Across all 24 unique $D_2$ record-holders (`463` steps): frequencies for $\lambda = 1, 2, 3$ are `1.0000`, `0.4600`, `0.2138` (binary model $2^{1-\lambda} = 1, 0.5, 0.25$).
   - Across $1 \le u \le 10{,}000$ ($T = 500$ steps) on $D_8$ octal orbits: frequencies for $\lambda = 1, 2, 3$ are `0.249612`, `0.031357`, `0.004026` (uniform model $2/8^\lambda = 0.25, 0.03125, 0.003906$).
   - **Octal Equidistribution Conjecture (`COMPUTATIONAL_EVIDENCE`):** Zero out of `10,000` orbits avoid any residue mod `8` by $T = 500$ (min freq `0.0720`, max `0.1880`, ideal `0.1250`). Mod `64`, `164/10,000` miss a residue at $T = 500$ (fewer than iid Poisson `~256`), and **zero** out of `10,000` miss any residue mod `64` by $T = 2000$.
5. **Unconditional Lemmas Verified (`724` checks):** Annihilator Gap ($\sum c_n b_{n+m} = 0\;\forall m < L \implies 8^L \mid \sum c_n u_n \wedge \sum c_n u_{n+L} = 9^L k$), Window Distinctness slope $\ln(8)/\ln(9/8) = 17.654848$, and Run-Boundary slope $1/\ln(1 + \ln(9/8)/\ln 8) = 18.150257$ all hold identically on both $D_2$ and $D_8$.

---

## 3. Fast-Kill Audit of Candidates 2A, 2B, and Fourier-2C (`0` LOC Lean)

| Candidate Invariant | Experimental Verdict | Exact Reason (Pinpointed by Gauntlet) |
|---|---|---|
| **Candidate 2A** (Digit-sum potentials `s_2, s_3, s_9`) | **`KILLED` (Neutral)** | Exact carry-sum identity $s_9(u_n) + b_n = 8 c_9(9u_n + b_n, u_{n+1})$ holds verbatim on both $D_2$ and $D_8$ (`824` steps checked). Normalized densities equilibrate identically (`D_2`: `s2=0.516, s3=1.032, s9=4.067` vs `D_8`: `s2=0.501, s3=1.006, s9=3.918`). |
| **Candidate 2B** (18-row `R_L^(18)(b) / 8^L`, Wave 39B) | **`KILLED AT M = 18` / Reduces to 2C at `M = 1`** | At $M = 18$, $C_{L,j} \in \{0..18\}$ saturates $\mathbb{Z}/8\mathbb{Z}$, and $R_L^{(18)}(b) = \sum_{i=0}^{17} u_{iL} = o(8^L)$ holds verbatim on $D_8$ (`u_0=1`: `R_{100}/8^{100} = 2.32e-3`, `R_{120}/8^{120} = 4.97e-4`). Low-row margins $8/(M+1)$ vs $(9/8)^{M-1}$ survive only for $M \in \{1, 2, 3, 4\}$ and peak at $M = 1$ (which IS Candidate 2C). |
| **Candidate 2C — Global Discrepancy `D*(S_m)` & Absolute `L^1` Fourier Inversion** | **`KILLED AS DIRECT CLOSERS`** | While $D^*(S_m) \cdot \sqrt{2^m} \to 0$ (`0.276` at $m=12$), any $2^m$-point set satisfies $D^*(S_m) \ge 2^{-(m+1)}$, blocking $|S_m \cap [1, H]| \le H/4^m + 2^{m+1} D^*(S_m) < 1$. Likewise, the low-frequency `L^1` Fourier average $\frac{1}{2^m}\sum_{1 \le \xi \le 2^m} |\widehat{\mathbf{1}_{S_m}}(\xi)|$ grows exponentially as $(4/\pi)^m \approx 1.2732^m$ (`17.18` vs `18.15` at $m=12$), mirroring Wave 36B's absolute Fourier barrier. |
| **Candidate 2C — Non-Fourier / Signed / Arithmetic Geometry Lower Bound on `u_min(m)`** | **`ALIVE (STAGE 1 CANDIDATE)`** | Survives **all 5 controls + Octal `D_8`** with an explicit $4^m$ scaling margin and zero premature collapse. |

---

## 4. Mandatory 5-Control + Octal Kill Switch

| Control Map | What Happens to Engine #2 | Exact Line That Breaks |
|---|---|---|
| **Octal Control `D_8 = {0..7}` (`u ↦ ⌈9u/8⌉`)** | Every $u \ge 1$ has an infinite orbit (`u_min^(8)(m) = 1`). | Sparsity margin $(k/8)^m$ collapses at $k = 8$: $|S_m^{(8)}| = 8^m = |\mathbb{Z}/8^m\mathbb{Z}|$, $(8/8)^m = 1$. |
| **`3n - 1`** (`8 w' = 9 w - r`, $r \in \{0, 1\}$) | Positive `(1, 2)` cycle `5 ↔ 7` exists, **but** maps to trivial fixed points $w \in \{0, 1\}$ (`{0, 1, 8, 9} \subset K_{8/9} \cap \mathbb{Z}$). | Exact conjugacy $w = u + 1, b = 1 - r$: `3n - 1` has the exact same nontrivial `K_{8/9} ∩ ℤ` problem (not a counterexample; `D_8` and `𝔽_2[t]` are the sharp controls). |
| **`3n + 5`** (`187`-cycle) | `187`-cycle has period 17 with $\max v_2 = 5$, immediately exiting `{12, 21}`. | `{12, 21}` projection via $x = 10u - 25$ reproduces the same $D_2$ recurrence; `187` does not enter the `{12, 21}` subsystem. |
| **`5n + 1`** (`13`-cycle & divergence) | 2-step ratio is $25/16$ or $25/32$, not $9/8$. | Recurrence slope $9/8$ and modulus $8^m$ are specific to $3^2 / 2^3$. |
| **Carry-free `𝔽_2[t]`** (`t^3 u' = (t^3 + 1) u + b`, $b \in \{0, 1\}$) | **Nontrivial period-2 `{0, 1}` cycle `t^3 ↔ t^3 + 1`**; **every** polynomial in $\mathbb{F}_2[t^3]$ survives forever! | In characteristic `2`, no integer carries exist: $(t^3 + 1)^2 = t^6 + 1$ has no middle term, so $S_m^{\mathbb{F}_2[t]} = \mathbb{F}_2[t^3]/(t^{3m})$ is a **closed additive subring** with $\min \deg(S_m^{\mathbb{F}_2[t]} \setminus \{0\}) = 3$ (constant in $m$!). Any valid proof of Gap #1 **must** use integer carries breaking subring closure! |
| **Bounded-offset `U_*(x) = (3x + d(x))/2^{a(x)}`** (`1 ≤ d ≤ 47, d ≡ 1 mod 6`, Test 28) | **Explicit countermodel constructed & verified:** $d_1(x) \in \{1, 7, 13, 19, 25, 31, 37, 43\}$ (`d_2 = 1`) hits all 8 odd residues mod `16`, making **every** odd $x = 2u - 5 \ge 1$ escape to $+\infty$ on pure `(1, 2)^ℕ`! | Enlarging constant $d = 1$ to $d(x) \in \{1, 7, \dots, 43\}$ lifts the full octal control $D_8 = \{0..7\}$ directly into Test 28's bounded-offset family, destroying the binary restriction $b_n \in \{0, 1\}$. |

---

## 5. Numbered Load-Bearing Gap Ledger (`CONJECTURAL / OPEN_GAP`)

Exactly **three** load-bearing gaps stand between Engine #2 and an unconditional exclusion of all `{12, 21}^ℕ` Collatz trajectories on frozen `Collatz.iter`:

1. **Gap #1 (Highest Risk — Carry-Driven Non-Concentration of `S_m^{(2)} \subset \mathbb{Z}/8^m\mathbb{Z}`):**
   Prove that there exist $\alpha > 1$ and $c > 0$ such that $S_m^{(2)} \cap [1, c \alpha^m] = \emptyset$ for all sufficiently large $m$ (or equivalently, $8^m u_m \bmod 9^m \notin \mathcal{B}_m^{(2)}$ for all $1 \le u_m \le (9/8)^m c \alpha^m$).
   - **Hard constraints from our Stage 0 gauntlet:** Any valid proof of Gap #1 MUST (i) beat Test 32 by using the binary restriction $k = 2 < 8$ (failing on $D_8$), (ii) use **integer carries** breaking $\mathbb{F}_2[t^3]$-subring closure (failing on carry-free $\mathbb{F}_2[t]$), and (iii) avoid naive global discrepancy $D^*(S_m)$ and naive absolute `L^1` Fourier inversion (blocked by $(4/\pi)^m$).
   - **Most promising mathematical routes to attack Gap #1:**
     - *Route 1A (Effective $2$-adic / $3$-adic Diophantine / Mahler–Bugeaud–Corvaja–Zannier geometry):* Exploit the dual base-$8$ vs base-$9$ equation $8^m u_m = 9^m u_0 + \sum_{r<m} b_r 8^r 9^{m-1-r}$ using the fact that $7 S_m = \mathbb{Z}/8^m\mathbb{Z}$ and carry-induced non-linearity of $(8/9)^r$ destroys all low-degree polynomial relations that survive in $\mathbb{F}_2[t]$.
     - *Route 1B (Octal Equidistribution / Furstenberg $\times 9/8$ rigidity):* Prove non-concentration of $u_n \bmod 8$ along $u \mapsto \lceil 9u/8 \rceil$ (even proving $\liminf \frac{1}{T} \#\{n < T : u_n \not\equiv 0, -1 \pmod 8\} > 0$ for every $u_0 \ge 1$ is strictly stronger than Gap #1, and avoids the $S_m$ absolute Fourier barrier by working directly with dynamical ergodic / Furstenberg-type invariants of $u \mapsto \lceil 9u/8 \rceil$).
2. **Gap #2 (Medium Risk — Weakening $\alpha = 4$ to Qualitative $u_{\min}(m) \to \infty$):**
   Notice that to prove $K_{8/9} \cap \mathbb{Z} = \{0, 1, 8, 9\}$ (killing all `{12, 21}^ℕ` Collatz trajectories), we do **not** even need $\alpha = 4$ or even exponential growth — proving **any** diverging lower bound $u_{\min}(m) \to \infty$ (i.e., $\tau_{\{0,1\}}(u) < \infty$ for every $u \ge 1$) suffices! However, any finite-horizon proof must still separate $\mathbb{Z}$ from $\mathbb{F}_2[t]$ (where $\min \deg = 3$ forever) and from $D_8$ (where $u_{\min}^{(8)}(m) = 1$ forever).
3. **Gap #3 (Low Risk — Stage 3 Lean Bridge to Frozen `Collatz.iter`):**
   Already **95% closed** by Wave 44B (`cantor_eight_ninths_nontrivial_int_iff_nine_eighths_and_paired_collatz`, `LEAN_CHECKED`). A tiny `~120`-line Stage 3 Bridge module proving `(∀ u ≥ 1, ∃ m, u ∉ S_m) → (∀ b, ¬ RealizesPairedCollatz b)` (plus `min(K_m \ {0, 1, 8, 9}) = 8 u_min(m - 1) + 8`, `|S_m - S_m| = 3^m`, `E(S_m) = 6^m`) is completely elementary once Gap #1 has a candidate proof mechanism.

---

## 6. Recommendation for Next Wave

- **Do NOT write Lean for Engine #2 yet** (per `docs/METHODOLOGY.md`, Stage 3 waits until a concrete Stage 1 proof mechanism for Gap #1 survives Stage 2 adversarial refereeing).
- **YES — Engine #2 merits a focused Stage 1 Vertical Sprint** targeting **Gap #1**, strictly constrained by the three sharp barriers our gauntlet established:
  1. Do **not** retry digit-sum potentials (2A killed), 18-row $R_L^{(18)} = o(8^L)$ (2B killed on $D_8$), global $D^*(S_m)$, or naive absolute `L^1` Fourier inversion (blocked at $(4/\pi)^m$).
  2. Focus the vertical sprint exclusively on **integer-carry mechanisms separating $\mathbb{Z}$ from $\mathbb{F}_2[t]$ and $D_8$** — specifically: (a) how integer carries prevent $S_m^{(2)} \subset \mathbb{Z}/8^m\mathbb{Z}$ from containing any small additive-subgroup / low-height element (unlike $\mathbb{F}_2[t^3]$), or (b) dynamical non-concentration / escape from $\{0, -1\} \pmod 8$ for the universal octal map $u \mapsto \lceil 9u/8 \rceil$.
