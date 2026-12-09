# Wave 11F — Non-Periodic Smooth-Factor CRT Forcing ($> 2^{71}$) & Chamberland Real Attracting-Cycle Hunt

**Date:** 2026-12-06  
**Deliverables:**
- Lean 4 module: [`Collatz/Wave11/SmoothFactorAndChamberlandForcing.lean`](../../Collatz/Wave11/SmoothFactorAndChamberlandForcing.lean) — **42 public theorems**, `lake env lean` exit code `0` (25s), **0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom axioms** (all 42 EOF `#print axioms` strictly subsets of `[propext, Classical.choice, Quot.sound]`).
- Exact-arithmetic script: [`scripts/wave11_11f.py`](../../scripts/wave11_11f.py) — pure arbitrary-precision Python `int`/`Fraction` for Attack 1 and 70-digit `Decimal` (zero float contamination) for Attack 2; ran cleanly in 16.73s.
- Frozen target check: `Collatz/Statement.lean` SHA-256 unchanged (`9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`).

---

## Executive Verdict

- **No counterexample to `Collatz.Conjecture` was found** (epistemic status of `¬ Collatz.Conjecture`: **OPEN**).
- Both post-pivot adversarial forcing angles succeeded technically and revealed sharp structural obstructions:
  1. **Attack 1 (Non-Periodic Smooth-Factor MITM Forcing):** The split-word MITM solver cleanly eliminated period collapse (blindly recovering genuine non-periodic cycles across $3n-1, 3n+5, 3n+13, 3n+29$) and forced divisibility of $C(\mathbf{a})$ by smooth factors up to $M = 24{,}693{,}743$ on Bařina-clearing signatures ($K \ge 1.375 \times 10^{11}$). However, every resulting $2$-adic positive lift $x_0 \ge 2^{71}$ pruned strictly below $2^{71}$ in $1\text{--}198$ `Collatz.step` ticks, and exhaustive $3n+1$ MITM ($5 \le S \le 22$) returned **0** nontrivial integer cycles.
  2. **Attack 2 (Chamberland Real-Analytic Attracting-Cycle Hunt):** All 200 positive critical points $c_1, \dots, c_{200}$ of $f(x) = \frac{x}{2} + \frac{1+2x}{4}(1 - \cos(\pi x))$ were resolved at 42–70 digit `Decimal` precision: **197** converge to $\{1, 2\}$, **3** (`c_1, c_3, c_5`) converge to a genuine **non-integer real attracting 2-cycle** $A^* = \{1.1925319070\dots, 2.1386563355\dots\}$ (multiplier $-0.23075263\dots$), and **0** diverge or hit higher cycles. Moreover, we proved in Lean 4 that **every positive fixed point $\mu > 0$ is strictly repelling** (`|f'(μ)| > 1`) and that **no integer can ever enter the attracting basin of $A^*$ or any non-integer attracting cycle** (`no_int_in_noninteger_cycle_basin`).

---

## Attack 1 — Non-Periodic Exact Split-Word MITM Forcing on Smooth-Factor Moduli

### 1.1 Formal Algebraic Foundation (`Collatz/Wave11/SmoothFactorAndChamberlandForcing.lean`)
For the generalized shortcut map $T_d(n) = n/2$ (even) or $(3n+d)/2$ (odd) with odd $d \in \mathbb{Z}$, a binary parity word $\mathbf{a} = \mathbf{a}_L \mathbin{++} \mathbf{a}_R \in \{0,1\}^S$ ($S = S_1 + S_2 \ge 1$, weight $K = K_1 + K_2$) obeys:
- **Split-word identity** (`wordC_append`): $C(\mathbf{a}_L \mathbin{++} \mathbf{a}_R) = 3^{K_2} C(\mathbf{a}_L) + 2^{S_1} C(\mathbf{a}_R)$.
- **Exact biconditional cycle criterion** (`split_word_cycle_iff`):
  $$\bigl(\mathrm{parityWord}_d(S, x) = \mathbf{a}_L \mathbin{++} \mathbf{a}_R \;\land\; T_d^{[S]}(x) = x\bigr) \iff (2^S - 3^K) x = d \cdot \bigl(3^{K_2} C(\mathbf{a}_L) + 2^{S_1} C(\mathbf{a}_R)\bigr).$$
- **Smooth-factor necessary congruence** (`split_word_mitm_mod_necessary`, `split_word_mitm_mod_necessary_3n1`): any smooth divisor $M \mid (2^S - 3^K)$ must divide $d \cdot (3^{K_2} C(\mathbf{a}_L) + 2^{S_1} C(\mathbf{a}_R))$.
- **No period collapse** (`primitive_word_minimal_period`): any shorter cycle period $p$ forces the parity word to be $p$-periodic, so primitive words cannot collapse.
- **Exact bridge to `Collatz.iter`** (`collatz_iter_of_shortcutIter_one`): every `shortcutIter 1` orbit on $\mathbb{N}$ is an exact `Collatz.iter` orbit of tick length $S + K$.

### 1.2 Blind Non-Periodic Calibration ($3n-1, 3n+5, 3n+13, 3n+29$)
The exact MITM solver recovered genuine primitive non-periodic cycles across all four calibration maps with **zero period collapse**:

| Map ($3n+d$) | $(S, K)$ | $D = 2^S - 3^K$ | Recovered Positive Primitive Cycles (`min_x`, word) | Lean Witness |
|---|---:|---:|---|---|
| $3n-1$ | $(3, 2)$ | $-1$ | `5` (`110`) | — |
| $3n-1$ | $(11, 7)$ | $-139$ | `17` (`11110111000`) | `witness_3n_minus_1_cycle_17` |
| $3n+5$ | $(3, 1)$ | $5$ | `1` (`100`) | — |
| $3n+5$ | $(5, 3)$ | $5$ | `19` (`11100`), `23` (`11010`) | `witness_3n_plus_5_cycles_19_23` |
| $3n+13$ | $(4, 1)$ | $13$ | `1` (`1000`) | — |
| $3n+13$ | $(8, 5)$ | $13$ | 7 cycles: `211, 227, 251, 259, 283, 287, 319` | `witness_3n_plus_13_cycle_211` |
| $3n+29$ | $(5, 1)$ | $29$ | `1` (`10000`) | — |
| $3n+29$ | $(17, 9)$ | $111{,}389$ | `11` (`11101011011001000`) | `witness_3n_plus_29_cycle_11` |

### 1.3 Attack 1A — Exact $3n+1$ Zero Counts ($S \le 22$) & Medium Smooth-Factor Forcing ($32 \le S \le 64$)
- **Exhaustive MITM ($5 \le S \le 22$, tightest $K = \lfloor S \log_3 2 \rfloor$):** **0** nontrivial integer cycles across all 18 tightest signatures (even where uniform expectation $\binom{S}{K}/D > 1$, e.g., $(S,K)=(8,5), D=13, \mathbb{E}[0]=4.31 \to$ observed `0`; $(S,K)=(5,3), D=5, \mathbb{E}[0]=2.00 \to$ observed `0`; $(S,K)=(16,10), D=6487, \mathbb{E}[0]=1.23 \to$ observed `0`). Only $(6, 3)$ yielded 2 trivial non-primitive rotations of $(10)^3$ (`x₀ ∈ {1, 2}`).
- **Composite medium signatures ($32 \le S \le 64$):** Using 3-block non-periodic MITM $\mathbf{a}_L \mathbin{++} \mathbf{a}_{\text{mid}} \mathbin{++} \mathbf{a}_R$ modulo smooth factors $M_{\text{used}} \mid D$, we forced exact rational denominator cancellation on the top 8 composite signatures:
  - $(S=60, K=36)$: $M_{\text{used}} = 2{,}603{,}965 = 5 \cdot 7 \cdot 13 \cdot 59 \cdot 97$, reducing denominator from 60 bits to 39 bits (`int_cycle = False`).
  - $(S=52, K=32)$: $M_{\text{used}} = 7{,}151{,}935 = 5 \cdot 7 \cdot 233 \cdot 877$, reducing denominator from 52 bits to 29 bits.
  - $(S=48, K=30)$: $M_{\text{used}} = 810{,}901 = 7^2 \cdot 13 \cdot 19 \cdot 67$, reducing denominator from 47 bits to 27 bits.
  - **Bařina $2^{71}$ replay:** All 24 exact $2$-adic positive lifts $x_0 \ge 2^{71}$ pruned strictly below $2^{71}$ within **1–26** `Collatz.step` ticks. Two concrete replays are formally certified in Lean 4:
    - `replay_medium_S59_prunes_below_barina`: $x_0 = 2361689610030074615515 \ge 2^{71} \xrightarrow{13\text{ ticks}} 2241760059520734888947 < 2^{71}$.
    - `replay_medium_S44_prunes_below_barina`: $x_0 = 2361183254124929092207 \ge 2^{71} \xrightarrow{26\text{ ticks}} 2127464446606795318082 < 2^{71}$.

### 1.4 Attack 1B — Bařina-Clearing Astronomical Signatures ($K \ge 1.375 \times 10^{11}$)
Using exact modular exponentiation against all primes $p \le 200{,}000$, we factored smooth parts of $2^S - 3^K$ for actual continued-fraction upper convergents of $\log_2 3$ and CRT-engineered smooth signatures, then solved $C(\mathbf{a}_L \mathbin{++} \mathbf{a}_{\text{bulk}} \mathbin{++} \mathbf{a}_R) \equiv 0 \pmod{M_{\text{used}}}$ via exact 18+18-bit MITM and replayed exact 80-bit $2$-adic lifts $x_0 \ge 2^{71}$:

| Signature | $K$ | $S$ | $S - K\log_2 3$ | Smooth $M_{\text{full}}$ ($p \le 2 \cdot 10^5$) | MITM $M_{\text{used}}$ | Prune Steps ($< 2^{71}$) |
|---|---:|---:|---:|---|---:|---:|
| `CF_upper_conv n=23` | `137,528,045,312` | `217,976,794,617` | `1.296e-12` | 0 primes | `1` | 167 |
| `CF_upper_conv n=25` | `5,409,303,924,479` | `8,573,543,875,303` | `9.512e-14` | 0 primes | `1` | 167 |
| `CF_upper_conv n=27` | `11,571,718,688,839` | `18,340,740,190,704` | `1.861e-14` | $23 \cdot 563 \cdot 1907 \cdot 18661$ (12 digits) | `24,693,743` | 143, 151, 160 |
| `CRT_smooth L=360` | `137,501,524,800` | `217,934,760,600` | `1.993e-2` | 44 prime-powers (137 digits) | `10,635,625` | 143, 164, 167 |
| `CRT_smooth L=720` | `137,507,380,560` | `217,944,041,760` | `6.703e-3` | 44 prime-powers (128 digits) | `8,083,075` | 136, 164, 198 |

Two astronomical smooth-factor divisibilities are formally certified in Lean 4 via base-16 Horner `Nat.ModEq` chains (`barina_conv27_smooth_factors` and `barina_crt720_smooth_factors`).

---

## Attack 2 — Chamberland Real-Analytic Critical-Point & Attracting-Cycle Hunt

For Chamberland's (1996) analytic interpolation $f(x) = \frac{x}{2} + \frac{1 + 2x}{4}(1 - \cos(\pi x))$:

### 2.1 High-Precision `Decimal` Findings (`scripts/wave11_11f.py`)
1. **Complete Resolution of First 200 Positive Critical Points $c_1, \dots, c_{200}$:**
   - Every interval $(2m-1, 2m)$ ($1 \le m \le 100$) contains one local maximum $c_{2m-1} \in (2m-1, 2m-1/2)$ and one local minimum $c_{2m} \in (2m-1/2, 2m)$.
   - Tracing all 200 critical points at 42-digit precision (polished to 70 digits) resolved **200 / 200** (0 undecided, 0 diverging to $+\infty$):
     - **3 critical points** — `c_1 ≈ 1.1809387090`, `c_3 ≈ 3.0847948461`, `c_5 ≈ 5.0547219169` — converge to the **non-integer real attracting 2-cycle**
       $$A^* = \{\alpha_1, \alpha_2\} \approx \{1.19253190704664021486\dots, \; 2.13865633551670556825\dots\},$$
       with multiplier $\lambda(A^*) = f'(\alpha_1)f'(\alpha_2) \approx -0.23075263205041946 \in (-1, 0)$ and $\mathrm{dist}(A^*, \mathbb{Z}) \approx 0.1386563355$.
     - **197 critical points** — all local minima $c_{2m}$ ($1 \le m \le 100$) and all local maxima $c_{2m-1}$ for $m \ge 4$ (`c_7, c_9, ..., c_199`) — converge to the trivial integer Collatz 2-cycle $\{1, 2\}$ (multiplier $3/4$).
2. **Exact Separating Repelling 2-Cycle:**
   - Between $\{1, 2\}$ and $A^*$, we located the exact repelling 2-cycle
     $$\{r_1, r_2\} \approx \{1.02368611975954472025\dots, \; 2.03342092676574787202\dots\}, \quad \lambda = +1.2147801311235721 > 1.$$
   - Thus the immediate attracting basin of $\{1, 2\}$ extends only $+0.023686$ to the right of $1$. That explains why $c_1, c_3, c_5$ (whose integer offsets $c_{2m-1} - (2m-1)$ are $0.1809, 0.0848, 0.0547$) cross $r_1$ into $\mathcal{B}(A^*)$, whereas for $m \ge 4$ the offset shrinks below $0.0403$ and lands inside $\mathcal{B}(\{1, 2\})$.
3. **Fixed Points, Negative Schwarzian, and Attracting-Cycle Census on $[0, 1000]$:**
   - All **1,000** positive fixed points in $(0, 1000]$ are strictly repelling: $\min_{1 \le k \le 1000} |f'(\mu_k)| = f'(\mu_1) \approx 1.61429154$ at $\mu_1 \approx 0.27773377$.
   - Sampled Schwarzian derivative on $(0, 200]$ (step $0.1$): $\max Sf(x) \approx -7.7611 < 0$ (0 positive samples), matching Chamberland's negative-Schwarzian regime.
   - Across the 200 critical points, 2,100 basin-sweep seeds, and fine-grid period $p \le 6$ scan on $[0, 12]$, **exactly 3 attracting cycles** were found on $[0, 1000]$: $\{0\}$ ($\lambda = 1/2$), $\{1, 2\}$ ($\lambda = 3/4$), and $A^*$ ($\lambda \approx -0.2308$).

### 2.2 Formal Lean 4 Certificates (`Collatz/Wave11/SmoothFactorAndChamberlandForcing.lean`)
- `chambF_int_eq_shortcutG`, `chambF_iter_maps_int_to_int`: exact integer interpolation and forward invariance of $\mathbb{Z}$ under `chambF^[k]`.
- `hasDerivAt_chambF`, `hasDerivAt_chambF_iter_int`, `chambF_pos_cycle_attracting`: every positive integer cycle of length $S \ge 1$ with $K$ odd steps has exact multiplier $3^K / 2^S \in (0, 1)$.
- `chambF_cycle_one_two_local_contraction`: certified real contraction $\exists \delta > 0, \forall |x - 1| < \delta, |(f \circ f)(x) - 1| \le \frac{4}{5}|x - 1|$.
- `chambF_exists_fixed_point_mu1`, `chambF_exists_fixed_point_intervals`: exact IVT existence of $\mu_1 \in (1/4, 1/2)$ and all infinitely many positive fixed points in $(2k - 1/2, 2k)$ and $(2k, 2k + 1/2)$.
- `chambF_exists_critical_points`: exact IVT existence of all infinitely many positive critical points $c_{2m-1} \in (2m-1, 2m-1/2)$ and $c_{2m} \in (2m-1/2, 2m)$.
- `chambF_all_pos_fixed_points_repelling`: **global proof** that EVERY positive fixed point $\mu > 0$ on $(0, \infty)$ satisfies $|f'(\mu)| > 1$ (via strict concavity of $(1+2t)\cos(\pi t) - 1$ on $[0, 1/4]$ and exact trigonometric identity $\sin^2(\pi \mu) = \frac{4\mu(1+\mu)}{(1+2\mu)^2}$).
- `chambF_exists_nonint_2cycle`: **closed-form IVT certification** of Chamberland's hidden non-integer 2-cycle $A^* = \{\alpha_1, \alpha_2\}$ with $\alpha_1 \in (7/6, 5/4)$ and $\alpha_2 = f(\alpha_1) \in (2, 5/2)$ (using only exact values of $\cos(\pi/4), \cos(\pi/6)$ and the double-angle bound $0.92 < \cos(\pi/8) < 0.925$).
- `no_int_in_noninteger_cycle_basin`, `no_int_in_chamberland_nonint_2cycle_basin`: **Discrete-Invariance Basin Obstruction** proving that ZERO integers (and hence ZERO positive integers $\ge 2^{71}$) can ever converge to $A^*$ or any finite set disjoint from $\mathbb{Z}$.

---

## Honest Open Gaps & Wave 12 Priorities

1. **Smooth-Factor Residual Cofactor Gap (Attack 1):** Forcing $C(\mathbf{a}) \equiv 0 \pmod M$ for a smooth divisor $M \mid (2^S - 3^K)$ ($M \sim 10^7\text{--}10^{12}$) still leaves an enormous unfactored/large cofactor $D / M$ (thousands to $10^{11}$ bits wide at Bařina scale). Solving $C(\mathbf{a}) \equiv 0 \pmod M$ gives no leverage on $C(\mathbf{a}) \bmod (D/M)$, and the $2$-adic shadow lifts $x_0 \ge 2^{71}$ immediately revert to typical negative drift ($\log_2(3/4) < 0$) once the forced prefix ends.
   - *Wave 12 priority:* To force a genuine integer cycle rather than a partial denominator cancellation, any future modular attack must target **fully factored** or **lattice/LLL-reduced** global $C(\mathbf{a}) = x_0(2^S - 3^K)$ constraints (or exploit algebraic norm equations $2^S - 3^K$ with near-complete factorizations), rather than isolated smooth factors $M \ll D$.
2. **Chamberland Real-Analytic Obstruction (Attack 2):** Because $\mathbb{Z}$ is closed and $f$-invariant, **no non-integer attracting cycle** (like $A^*$) can ever trap an integer. Conversely, any hypothetical nontrivial positive integer cycle $x_0 \ge 2^{71}$ MUST be its own attracting periodic orbit of $f$ with negative Schwarzian, hence (by Singer's theorem, once $Sf < 0$ is formally proved on $(0, \infty)$) its immediate basin must capture at least one critical point $c_k$.
   - *Wave 12 priority:* Formalize `Sf(x) < 0` on $(0, \infty) \setminus \{c_k\}$ in Lean 4 and investigate whether the asymptotic shadow $c_{2m-1} - (2m-1) \sim \frac{6}{\pi^2(4m-1)}$ can be used analytically to relate critical-point basins directly to integer stopping-time stability.
3. **Attractor Certification of $A^*$:** While `chambF_exists_nonint_2cycle` formally proves existence of $\alpha_1 \in (7/6, 5/4)$ with $f(f(\alpha_1)) = \alpha_1$ and `no_int_in_chamberland_nonint_2cycle_basin` proves zero integers converge to $\{\alpha_1, f(\alpha_1)\}$, formally bounding $|(f \circ f)'(\alpha_1)| < 1$ on a tighter sub-interval around $1.19253$ (confirming $A^*$ is attracting in Lean, not just numerically $\lambda \approx -0.2308$) remains an optional refinement.
