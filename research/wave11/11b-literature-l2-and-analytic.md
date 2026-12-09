# Wave 11B — Complex/Real Analytic Collatz Extensions, Conway/FRACTRAN Undecidability Boundary & Literature Sweep `L2`

**Status:** `LEAN_CHECKED` (70 public theorems in [`Collatz/Wave11/AnalyticAndUndecidability.lean`](../../Collatz/Wave11/AnalyticAndUndecidability.lean), 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, standard axioms only) + `COMPUTATIONAL_EVIDENCE` ([`scripts/wave11_11b.py`](../../scripts/wave11_11b.py), 80-digit `Decimal`).
**Frozen target:** `Collatz/Statement.lean` untouched (SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`).

---

## Executive Verdict (Brutally Honest Assessment of Escape Hatch 4)

1. **Genuine Sign-Symmetry Break (`LEAN_CHECKED`):** Chamberland's entire holomorphic extension $f(z) = z + \frac{1}{4} - \frac{2z+1}{4}\cos(\pi z)$ **genuinely separates `3n+1` from `3n-1`** at the level of smooth/holomorphic dynamics! Along *every* $S$-step integer cycle with $K$ odd steps, the cycle multiplier is identically $(f^{[S]})'(n) = 3^K / 2^S$. Because $(2^S - 3^K) n = C > 0$:
   - **Every positive integer cycle (`3n+1`) is strictly attracting ($0 < 3^K/2^S < 1$)** and sits inside an open geometrically contracting Fatou basin (`positive_cycle_attracting`, `positive_cycle_local_attracting_basin`).
   - **Every negative integer cycle (`3n-1`, including `-1`, `-5`, `-17`) is strictly repelling ($3^K/2^S > 1$)** and sits in the Julia set (`negative_cycle_repelling`, `negative_cycle_local_repelling`).
   Unlike purely $2$-adic, mod-$2^a 3^b$, or bulk base-6 mechanisms killed in Waves 1–10, analytic dynamics **sees the sign of $+1$ vs. $-1$ immediately**.

2. **Why Analytic Dynamics Alone Does Not Close Collatz (`LEAN_CHECKED` + `OPEN_OBSTRUCTION`):**
   - **No Speiser/Eremenko–Lyubich finiteness:** Although Fatou's Theorem forces every attracting positive cycle to attract a singular value, we proved unconditionally in Lean (`chamberland_critical_points_infinite_and_unbounded_values`) that $f$ has **infinitely many real critical points** (two in every $(2m+1, 2m+2)$) with **unbounded critical values** ($f(c) \ge c/2 \to \infty$). Thus $f \notin \mathcal{S}$ (Speiser class) and $f \notin \mathcal{B}$ (Eremenko–Lyubich class).
   - **Integer-shadowing pathology (`COMPUTATIONAL_EVIDENCE`):** Every positive integer $n \ge 2$ sits at distance $O(1/n)$ from a critical point of $f$ ($\pi^2(2n+1)(c_{2m+1}-(2m+1)) \to 6$ and $\pi^2(2n+1)((2m+2)-c_{2m+2}) \to 2$), which is the *same* $O(1/n)$ scale on which the local linear basin around $n$ breaks down ($|f''(n)| \sim \frac{\pi^2}{2} n$). Controlling all infinitely many critical-point orbits is therefore **essentially equivalent in difficulty to controlling all positive integer orbits**.
   - **Non-integer attractors exist:** Chamberland's $f$ already possesses a second attracting 2-cycle $A_2 \approx \{1.1925319, 2.1386563\}$ (multiplier $-0.2307526\dots$) that captures $c_1, c_3, c_5$.
   - **Wandering-domain barrier (Letherman–Schleicher–Wood 1999):** Embedding `Collatz` into holomorphic dynamics converts divergent integer orbits into wandering Fatou domains of transcendental entire functions outside class $\mathcal{B}$—a regime where Baker (1976) proved wandering domains *do* exist in general, so no off-the-shelf Sullivan no-wandering-domain theorem applies.

3. **Exact Undecidability Boundary (`LEAN_CHECKED`):**
   - `Collatz.step` and `shortcutNat` sit at modulus **$P = 2$**, the smallest nontrivial modulus (`genCollatz_mod1_universal_one_iff` classifies $P = 1$ completely).
   - Every valid FRACTRAN program compiles identically into a **homogeneous** `ConwayMap P` (`fractran_to_conway_step`, `fractran_to_conway_iter`), and Minsky 2-counter machine increment/decrement/zero-branch steps embed cleanly via prime-power Gödel encoding $p_s \cdot 2^{r_1} 3^{r_2}$ (`fractran_inc_step`, `fractran_dec_pos_step`, `fractran_dec_zero_step`).
   - However, we proved the **Prime-Divisor Invariance Boundary** (`conwayMap_prime_dvd_invariant`, `conwayMap_mod2_odd_prime_never_reaches_one`, `conwayMap_two_erasable_primes_dvd_modulus`): any homogeneous `ConwayMap P` preserves divisibility by every prime $p \nmid P$. At $P = 2$, no homogeneous Conway map can erase *any* odd prime factor, and erasing two distinct register primes $p \ne q$ requires $p q \mid P$ (so $6 \mid P$ for $2, 3$, plus state primes for control flow).
   - Thus `Collatz.step` escapes homogeneous $P = 2$ triviality **purely via its inhomogeneous $+1$ offset**, while sitting strictly below Conway's multi-prime universal regime—in the same $P = 2$ inhomogeneous boundary class as the 2024 `BB(6)` cryptid **Antihydra**.

---

## 1. Pillar 1 — Chamberland's Entire Extension & Fatou/Julia Sign Asymmetry (`LEAN_CHECKED`)

All declarations live in `Collatz.Wave11.AnalyticAndUndecidability` inside [`Collatz/Wave11/AnalyticAndUndecidability.lean`](../../Collatz/Wave11/AnalyticAndUndecidability.lean).

### 1.1 Exact Interpolation & Equivalence with Frozen `Collatz.Conjecture`
- **Shortcut entire extension:**
  $$f(x) = x + \frac{1}{4} - \frac{2x+1}{4}\cos(\pi x), \qquad f_{\mathbb{C}}(z) = z + \frac{1}{4} - \frac{2z+1}{4}\cos(\pi z).$$
  Kernel-proved: `chamberlandC_entire : Differentiable ℂ chamberlandC`, `chamberland_int_eq_shortcutZ`, `chamberland_iter_int`, `chamberlandC_iter_int`, and `conjecture_iff_chamberland` (directly equivalent to the frozen `Collatz.Conjecture`).
- **Uncompressed extension:**
  $$f_{\mathrm{std}}(x) = \frac{x}{2} + \frac{2 + 5x}{4}(1 - \cos(\pi x)).$$
  Kernel-proved: `chamberlandStd_nat_eq_step`, `chamberlandStd_iter_nat`, `conjecture_iff_chamberlandStd`, and `hasDerivAt_chamberlandStd_iter_nat` giving $(f_{\mathrm{std}}^{[N]})'(n) = 3^{\mathrm{odd}(N,n)} / 2^{\mathrm{even}(N,n)}$ directly along `Collatz.iter`.
- **Forward invariance on $[0,\infty)$:** `chamberland_nonneg_bounds` proves $x/2 \le f(x) \le (3x+1)/2$ for all $x \ge 0$.

### 1.2 The Cycle Multiplier & Sign-Asymmetry Theorem
By `shortcutZ_orbit_affine_identity`, every $S$-step `shortcutZ` trajectory satisfies $2^S x_S = 3^K x_0 + C$ with $C > 0$ whenever $K > 0$. On any nonzero cycle $x_S = x_0$ with $S \ge 1$, `shortcutZ_cycle_oddSteps_pos` gives $K > 0$, forcing:
$$(2^S - 3^K)\,x_0 = C > 0 \implies \begin{cases} 3^K < 2^S & \text{if } x_0 > 0 \text{ (`positive_cycle_pow_lt`),} \\ 2^S < 3^K & \text{if } x_0 < 0 \text{ (`negative_cycle_pow_gt`).} \end{cases}$$
Combining this with the chain-rule identity `cycle_multiplier_eq` ($(f^{[S]})'(n) = 3^K / 2^S$) and its complex counterpart `hasDerivAt_chamberlandC_iter_int` yields `chamberland_sign_asymmetry`:

| Integer Cycle ($T_{\mathbb{Z}}$) | Sign / System | $S$ | $K$ | Exact Multiplier $3^K / 2^S$ | Decimal | Holomorphic Regime | Lean Theorem |
|---:|:---|---:|---:|---:|---:|:---|:---|
| $0 \to 0$ | zero fixed pt | 1 | 0 | $1/2$ | $0.50000000$ | **Attracting (Fatou)** | `trivial_cycles_explicit_attracting` |
| $1 \to 2 \to 1$ | positive (`3n+1`) | 2 | 1 | $3/4$ | $0.75000000$ | **Attracting (Fatou)** | `trivial_cycles_explicit_attracting` |
| Any $n > 0$ cycle | positive (`3n+1`) | $S$ | $K$ | $3^K / 2^S < 1$ | $< 1$ | **Attracting + open basin** | `positive_cycle_attracting`, `positive_cycle_local_attracting_basin` |
| $-1 \to -1$ | negative (`3n-1`) | 1 | 1 | $3/2$ | $1.50000000$ | **Repelling (Julia)** | `neg_cycles_explicit_repelling` |
| $-5 \to -7 \to -10 \to -5$ | negative (`3n-1`) | 3 | 2 | $9/8$ | $1.12500000$ | **Repelling (Julia)** | `neg_cycles_explicit_repelling` |
| $-17 \to \dots \to -17$ | negative (`3n-1`) | 11 | 7 | $2187/2048$ | $1.06787109$ | **Repelling (Julia)** | `neg_cycles_explicit_repelling` |
| Any $n < 0$ cycle | negative (`3n-1`) | $S$ | $K$ | $3^K / 2^S > 1$ | $> 1$ | **Repelling (Julia)** | `negative_cycle_repelling`, `negative_cycle_local_repelling` |

### 1.3 Critical-Point Classification, Schwarzian Negativity & Analytic Obstruction (`LEAN_CHECKED`)
- **Zero critical points on even-to-odd intervals:** `chamberlandDeriv_pos_on_even_odd` proves $f'(x) \ge 1/2 > 0$ on every $[2m, 2m+1]$.
- **Exact critical-point structure on odd-to-even intervals:**
  - `chamberlandDeriv_half_odd_neg`: $f'(2m + 3/2) = 1 - \pi(m + 1) < 0$.
  - `exists_critical_point_odd_interval` & `existsUnique_critical_point_odd_interval` (via `chamberlandDeriv2_neg_on_odd_half`): **unique** local maximum $c_{2m+1} \in (2m+1, 2m+3/2)$.
  - `exists_critical_point_even_interval`: local minimum $c_{2m+2} \in (2m+3/2, 2m+2)$.
- **Obstruction (`chamberland_critical_points_infinite_and_unbounded_values`):** For every $M \in \mathbb{R}$, there exists $c > M$ with $f'(c) = 0$ and $f(c) > M$. Therefore $f$ is outside both the Speiser class $\mathcal{S}$ and the Eremenko–Lyubich class $\mathcal{B}$.
- **Negative Schwarzian at all naturals:** `chamberland_schwarzian_neg_at_nat` proves $S_f(n) < 0$ for all $n \in \mathbb{N}$ (explicitly $S_f(2k) = 3\pi^2(1 - \pi^2(4k+1)^2/8) < 0$ and $S_f(2k+1) = -\pi^2 - \frac{3}{2}(\pi^2(4k+3)/6)^2 < 0$).
- **Immediate basin separator:** `exists_repelling_fixed_point_mu1` proves $\exists \mu_1 \in (0, 1/2)$ with $f(\mu_1) = \mu_1$.

---

## 2. Pillar 2 — High-Precision Critical-Point Orbit Census (`COMPUTATIONAL_EVIDENCE`)

Executed via `python3 scripts/wave11_11b.py` at **80-digit `Decimal` precision**, with sign-change certificates at tolerance $10^{-55}$ around every critical point.

### 2.1 Fixed Points and Chamberland's Non-Integer Attracting 2-Cycle $A_2$
- **First three positive repelling fixed points:**
  - $\mu_1 = 0.277733766171606094557190716173424\dots$, $f'(\mu_1) = +1.6142915370\dots$ (boundary of $[0, \mu_1)$, the immediate basin of $0$).
  - $\mu_2 = 1.577373244439689632549086456436157\dots$, $f'(\mu_2) = -2.2875463367\dots$.
  - $\mu_3 = 2.445707693657591994788067940739311\dots$, $f'(\mu_3) = +5.4750942699\dots$.
- **Chamberland's non-integer attracting 2-cycle $A_2 = \{a_1, a_2\}$:**
  - $a_1 = 1.192531907046640201193557653162754\dots$
  - $a_2 = 2.138656335516705562293337224936462\dots$
  - **Exact multiplier:** $(f^2)'(a_1) = -0.230752632050419182052\dots$ ($|< 1$, strictly attracting!).
- **Repelling 2-cycle separating $\mathrm{Basin}(\{1,2\})$ from $\mathrm{Basin}(A_2)$:**
  - $r_1 = 1.023686119759544720248913368548351\dots$, $r_2 = 2.033420926765747872015104760017167\dots$, multiplier $+1.2147801311235721144\dots > 1$.

### 2.2 Orbit Census of the First 200 Positive Critical Points ($c_1, \dots, c_{200}$)
All 200 positive critical points were certified and tracked to convergence (`0` undetermined, `0` escaped, `0` attracted to `0`):

| Critical-Point Family | Count | Converges to `{1, 2}` | Converges to `A_2` | Converges to `0` | Escapes |
|:---|---:|---:|---:|---:|---:|
| Local maxima $c_{2m+1} \in (2m+1, 2m+3/2)$ | 100 | 97 (`c_7, c_9, ..., c_199`) | **3 (`c_1, c_3, c_5`)** | 0 | 0 |
| Local minima $c_{2m+2} \in (2m+3/2, 2m+2)$ | 100 | 100 (all) | 0 | 0 | 0 |
| **Total ($c_1, \dots, c_{200}$)** | **200** | **197** | **3** | **0** | **0** |

### 2.3 Integer Shadowing Law & Schwarzian Audit
- **Asymptotic shadowing of every integer:**
  - At $c_{199} = 199.001523615185\dots$: $\pi^2(2 \cdot 199 + 1)(c_{199} - 199) = 5.999954$ (asymptotic limit **$6$**).
  - At $c_{200} = 199.999494655315\dots$: $\pi^2(2 \cdot 200 + 1)(200 - c_{200}) = 2.000008$ (asymptotic limit **$2$**).
  - *Structural consequence:* Every large integer $n$ already has a critical point at distance $\Theta(1/n)$, matching the curvature scale $1/|f''(n)| = \Theta(1/n)$. Hence verifying finite prefixes of critical points cannot rule out distant attracting integer cycles without an arithmetic or global complex-analytic mechanism.
- **Schwarzian derivative on $[0, 20]$:** Across 2,001 uniform sample points (excluding $|f'| < 10^{-6}$ poles at critical points, where $S_f \to -\infty$), **0 positive values** occurred; the global maximum was $S_f(0) = 3\pi^2 - \frac{3}{8}\pi^4 = -6.919595934482838\dots < 0$. By Singer's theorem (for negative-Schwarzian interval maps), every attracting cycle on $[0,\infty)$ must attract a critical point or boundary point—reinforcing our exact obstruction that there are infinitely many critical points.

---

## 3. Pillar 3 — Generalized Collatz, FRACTRAN & The Conway/Kurtz–Simon Undecidability Boundary (`LEAN_CHECKED`)

Our Lean formalization isolates four sharply separated tiers of periodically affine maps:

| Tier | Lean Type / Instance | Modulus $P$ | Offset $b_r$ | Prime Cancellation | Computational / Dynamical Status |
|:---|:---|:---|:---|:---|:---|
| **Tier 0 (Trivial)** | `GenCollatz 1` | $P = 1$ | any | none | Completely decidable (`genCollatz_mod1_universal_one_iff`: universal reachability of `1` $\iff a_0 = 0 \land b_0 = 1$). |
| **Tier 1 (Homogeneous $P=2$)** | `ConwayMap 2` | $P = 2$ | $b_r = 0$ | only $p = 2$ | Strictly too weak: every odd prime factor is a permanent invariant (`conwayMap_mod2_odd_prime_never_reaches_one`). |
| **Tier 2 (Inhomogeneous $P=2$)** | `collatzStdGen`, `collatzShortcutGen`, `fiveNPlusOneGen`, Antihydra | $P = 2$ | $b_1 \ne 0$ | breaks prime invariance via $+b_1$ | **Collatz boundary:** minimal nontrivial modulus; no prime-factor state register, no halting state; undecidability **unknown**. |
| **Tier 3 (Multi-prime Homogeneous / FRACTRAN)** | `ConwayMap P` / `FractranProg` | composite $P = \mathrm{lcm}(d_i)$ | $b_r = 0$ | all $p \mid P$ | **Turing-universal / $\Pi_2^0$-complete** (Conway 1972, Kurtz–Simon 2007): simulates arbitrary 2-counter Minsky machines via $p_s \cdot 2^{r_1} 3^{r_2}$. |

Key kernel-proved bridges in Section 5 of `AnalyticAndUndecidability.lean`:
- `fractran_to_conway_step` & `fractran_to_conway_iter`: exact, assumption-free compilation of every valid FRACTRAN program into a homogeneous `ConwayMap (fractranModulus prog)`.
- `fractran_inc_step`, `fractran_dec_pos_step`, `fractran_dec_zero_step`: exact one-step simulation of 2-counter Minsky register instructions on Gödel states $p_s \cdot 2^{r_1} 3^{r_2}$.
- `conwayMap_prime_dvd_invariant` & `conwayMap_two_erasable_primes_dvd_modulus`: erasing two distinct counter primes $p \ne q$ in a homogeneous Conway map forces $pq \mid P$ ($6 \mid P$ for primes $2, 3$), formally separating `Collatz` ($P = 2$) from Conway's homogeneous encoding.

---

## 4. Literature Sweep `L2` (Analytic Dynamics, Undecidability & Post-2024 Cryptid Frontier)

Wave 2's Literature Scout `L1` (`research/literature/01-recent-advances-2019-2026.md`) covered Tao (2022), Hercher/Simons–de Weger, Bařina ($2^{71}$), Krasikov–Lagarias, and Mazur (2026). This `L2` sweep covers the two orthogonal territories not surveyed in `L1`, using only verified results:

1. **Real-Analytic Extension & Negative Schwarzian (Chamberland 1996, *Dyn. Contin. Discrete Impuls. Syst.*):**
   - Introduced $f(x) = x + \frac{1}{4} - \frac{2x+1}{4}\cos(\pi x)$, proved $S_f < 0$ on $\mathbb{R}_{\ge 0}$, identified the immediate basin $[0, \mu_1)$ of $0$ and the second attracting 2-cycle $A_2$, and observed the dichotomy between attracting positive cycles and repelling negative cycles.
   - *Takeaway for our campaign:* Explains *why* `3n+1` and `3n-1` look opposite in smooth dynamics, but does **not** bypass the infinite-critical-point barrier.

2. **Holomorphic Dynamics & Wandering Domains (Letherman, Schleicher & Wood 1999, *Exp. Math.* 8(3), 251–260):**
   - Extended the Collatz map to entire functions $f : \mathbb{C} \to \mathbb{C}$ placing all integers in the Fatou set, and proved that **no integer lies in a Baker domain**; hence any integer with a divergent Collatz orbit must lie in a **wandering Fatou domain**.
   - *Takeaway:* Converts the "no divergent orbits" half of Collatz into a "no integer-containing wandering domains" question. However, standard no-wandering-domain theorems (Sullivan for rational maps; Eremenko–Lyubich / Goldberg–Keen for Speiser class $\mathcal{S}$) fail here because $f \notin \mathcal{S}$ and $f \notin \mathcal{B}$ (as we proved in Lean).

3. **Generalized Collatz Undecidability (Conway 1972, *Unpredictable Iterations*; Conway 1987, FRACTRAN; Kurtz & Simon 2007, TAMC 2007):**
   - Conway (1972) proved that homogeneous periodically linear maps (`ConwayMap P`) simulate Minsky register machines, making the halting/reachability problem for generalized Collatz functions undecidable.
   - Kurtz & Simon (2007) sharpened this to prove that the *universal* Generalized Collatz Problem ($\forall n > 0,\ \exists k,\ g^{[k]}(n) = 1$) is **$\Pi_2^0$-complete**.
   - *Takeaway:* Rules out any *universal* decision procedure over all `GenCollatz P`, but says nothing about decidability or truth of the fixed $P = 2$ inhomogeneous map `Collatz.step`.

4. **Busy Beaver Cryptids & Modulus-2 Collatz-Like Systems (Michel 2015, *LMCS*; `bbchallenge` BB(5) & Antihydra, 2024–2026):**
   - Pascal Michel (2015) showed that record-holding small Busy Beaver Turing machines systematically compile into Collatz-like congruence-class maps.
   - Following the formal resolution of $\mathrm{BB}(5) = 47{,}176{,}870$ by the `bbchallenge` project (2024), the 6-state machine **Antihydra** (discovered June 2024 by `mxdys` and analyzed by `Racheline`) reduced a concrete $\mathrm{BB}(6)$ halting question to the **modulus-2** inhomogeneous iteration $a_{k+1} = a_k + \lfloor a_k / 2 \rfloor$ ($a_0 = 8$, halting iff cumulative odd count $O > 2E$).
   - Our script verified Antihydra for 10,000 steps (`4954` even, `5046` odd, odd fraction `0.5046`, margin $2E - O = +4862$, bit length `5853`). Antihydra underscores how quickly $P = 2$ inhomogeneous maps hit the exact same parity-equidistribution wall as Collatz (a single pointwise orbit whose parity bias cannot yet be proved rigorously).

---

## 5. Honest Open Gaps & Concrete Wave 12 Priorities

### Open Gaps (Unresolved by Escape Hatch 4)
1. **Infinite singular-value obstruction:** Chamberland's $f$ lies outside $\mathcal{S}$ and $\mathcal{B}$. Can *any* entire function interpolating `Collatz` lie in $\mathcal{B}$ or $\mathcal{S}$? **No**—any entire function interpolating $n \mapsto n/2$ on evens and $(3n+1)/2$ on odds oscillates with amplitude $\sim n$ between consecutive integers, forcing infinitely many critical points with critical values $\to \infty$ (and indeed we can prove the general oscillation lower bound for *any* $C^1$ interpolation in Wave 12!).
2. **Global Schwarzian proof on all of $[0,\infty)$:** We kernel-proved $S_f(n) < 0$ at every $n \in \mathbb{N}$ and verified $S_f < 0$ across $[0, 20]$ numerically; a full Lean proof of $\forall x \ge 0,\ f'(x) \ne 0 \implies S_f(x) < 0$ is achievable by trigonometric polynomial bounds if needed, though by itself it still cannot overcome the infinitely many critical points.
3. **Full Kurtz–Simon $\Pi_2^0$-completeness:** We formalized the exact algebraic core (FRACTRAN $\to$ `ConwayMap P` + Minsky register step simulation + prime-divisor boundary), not a full Turing-to-2-counter compiler in Lean.

### Concrete Recommendations for Wave 12
- **Do NOT chase a Fatou/Speiser proof of Collatz via Chamberland's $f$:** Our Lean proof `chamberland_critical_points_infinite_and_unbounded_values` + integer-shadowing census shows why naive holomorphic dynamics hits an exact structural wall ($f \notin \mathcal{B}$).
- **Extract the ONE surviving gold nugget from Wave 11B:** The **sign-breaking inequality** $(2^S - 3^K) x_0 = C > 0$ is the exact mechanism separating `3n+1` (attracting, $3^K/2^S < 1$) from `3n-1` (repelling, $3^K/2^S > 1$). Any future proof attempt that genuinely separates `3n+1` from `3n-1` MUST use either:
  1. this global positivity/sign constraint ($C > 0$ vs $C < 0$, i.e., real-archimedean order coupled to $2$-adic parity), OR
  2. an arithmetic rigidity/density mechanism (such as Mazur's fixed-target lower density or $S$-unit / Baker bounds) that explicitly incorporates the sign of the inhomogeneous $+1$ term rather than working purely in a sign-invariant completion ($\mathbb{Z}_2$ or bulk base-6).
- **For Wave 12 meta-barrier closure:** Formalize the **Universal Interpolation Obstruction** (showing *every* $C^1$ real interpolation of `shortcutNat` must have infinitely many critical points with unbounded critical values, killing the entire class of naive real/complex-analytic Fatou-counting attacks at once).
