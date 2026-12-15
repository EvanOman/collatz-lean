# Wave 113A: Collatz on Thin Arithmetic Sequences (`P(n)`, Primes, Exponentials) & Circuit / Streaming Complexity of Parity Coding `\Phi_t` (Continents 117–118)

> **Status:** Unformalized research manuscript (`[P]` proof, `[C]` exact integer/rational verification, `[R]` attributed external result, `[H]` open/unproven). `Collatz.Conjecture` (`Collatz/Statement.lean`, SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**. Queued as **Candidate Dossier #25** for independent Stage-2 adversarial refereeing.

---

## Executive Summary

Wave 113A proves sharp probabilistic descent laws on thin polynomial, prime, and exponential sequences alongside exact circuit, parallel, quasilinear-time, and online-space complexity theorems for the finite-horizon Collatz parity bijection `\Phi_t` and its inverse `\Psi_t`:

1. **Continent 117 (`Test 144`, Candidate Dossier #25 — Collatz Trajectories on Thin Arithmetic Sequences):**
   - **Exact Local Laws & Beyond-Parameter Square Suffix Mixing (`§117.1–117.2`, `[P][C]`):** Proves exact limiting stopping-time laws `(2)` for every eventually positive nonconstant integer polynomial `P \in \mathbb{Z}[X]` (every square `> 1` and `n^2 + 1` drops in `1` or `2` steps; odd squares have second-record law `2 + \sigma_{\mathrm{odd}}`; `n^3` and all odd powers match the uniform-integer law). Proves that on odd squares `n \le Y`, the parity suffix at positions `m + 1, \ldots, 2m - 1` (`m = \lfloor (2/3 - \eta)\log_2 Y \rfloor`, **strictly beyond the parameter length `\log_2 Y`**) is within `O(Y^{-c_\eta})` total variation of fair bits `(3)` and exhibits joint binary–ternary thermalization `(4)` (while whole-word uniformity is strictly obstructed past `\log_2 Y`).
   - **Unconditional Real-Rescaling Power Descent to `\inf \theta = 0` (`§117.3`, `[P]`, zero `[R]`):** Using Weyl differencing (and an elementary quadratic collision bound for squares) on `\lfloor \alpha P(n) \rfloor / 2^b`, proves for **every** eventually positive nonconstant `P \in \mathbb{Z}[X]` and **every** fixed `0 < \theta < 1`, `\epsilon > 0`:
     $$\Pr_{n \le Y}\!\left(\left|\frac{\tau_\theta(P(n))}{\log_2 P(n)} - \frac{1 - \theta}{\mu}\right| > \epsilon\right) \ll_{P, \epsilon, \theta} Y^{-c} \qquad \Big(\mu = 1 - \tfrac12\log_2 3\Big),$$
     driving the accessible fixed exponent all the way to **`0`** unconditionally with a power-saving exceptional bound (extending directly to `3x - 1`, `3x + 5`, and primes `p`).
   - **Arbitrarily Slow Barriers, Prime Transfer, Whole-Orbit Peak Criterion, & Exponentials (`§117.4–117.8`, `[P][C][R]`):**
     - Using synchronized affine-candidate merging (`Pair`) and one-block ternary smoothing (`Lift`), proves that for every `P \in \mathbb{Z}[X]` and every `f(x) \to \infty`, all but `o(Y)` parameters `n \le Y` descend below `f(P(n))` within `O_P(\log n)` steps.
     - Proves an elementary Selberg binary-progression sieve + shift-fusion transfer bringing `117.4` and late-peak control to primes (explicitly **fast-killing** naive growing-modulus TV extrapolation from Bombieri–Vinogradov due to the `\varphi(q)` loss).
     - **Whole-Orbit Peak Criterion (`§117.6`):** For either polynomials or primes, the full peak ratio `M(x)/x` converges weakly to its exact random-walk law (`W_{\mathrm{sq}}`, `W_{\mathrm{odd}} = \tfrac32 W`) **if and only if** the sample fraction of unbounded orbits tends to `0`.
     - **Exponential Families (`§117.7`):** Proves sharp contrasting deterministic/local laws (`2^k + 1` has deterministic power descent exponent `\lambda/2 + o(1)` via `T^{2j}(2^k + 1) = 1 + 3^j 2^{k - 2j}`, while `2^k - 1` has deterministically diverging normalized peak `\ge (3/2)^k`; exact local laws for `5^k, 3^k \pm 1`; `33`-family/offset exact C census through `N = 10^5`, primes `\le 10^7`, and `k \le 2000`).

2. **Continent 118 (`Test 145`, Candidate Dossier #25 — Computational Complexity of the Parity Bijection `\Phi_t` and Inverse `\Psi_t`):**
   - **Uniform `\mathsf{TC}^0` Inversion & Nonuniform `\mathsf{AC}^0[2]` Lower Bounds (`§118.1–118.2`, `[P][C][R: HAB, RS]`):**
     - Proves `\Psi_t = \Phi_t^{-1}` belongs to **DLOGTIME-uniform `\mathsf{TC}^0`** (no hardwired inverse tables: `a^{K_t} = 1 + u`, inverse `\sum_{j < t} (-u)^j \bmod 2^t`).
     - Proves a self-contained **Triangular Majority Lemma** (the pullback of majority under any triangular permutation `w_i = x_i \oplus g_i(x_{<i})` is outside nonuniform `\mathsf{AC}^0[2]`), proving **both** `\Phi_t` and `\Psi_t` — even their **single last bit** — lie outside nonuniform `\mathsf{AC}^0[2]`, plus an explicit one-call **literal `\mathrm{MOD}_3` projection** for `\Psi_t` (checked on all `256` inputs of `t = 261` across `3x + 1, 3x - 1, 3x + 5, 5x + 1`).
     - **Carry-Free `\mathbb{F}_2[z]` Surprise (`§118.2`):** Proves the *actual* conditional carry-free map (`x/z` on even, `((1+z)x + d)/z` on odd) is nonlinear (`x_2 + x_0 x_1 + x_1 + x_0`) and that **both its forward and inverse last bits are ALSO outside nonuniform `\mathsf{AC}^0[2]`** (**fast-killing** an `\mathsf{AC}^0[2]` separation from integer Collatz!), while its forward map DOES admit logspace and bounded-fan-in **`\mathsf{NC}^2`** circuits via `w_j = [z^j] U^{K_j} x` transition tables.
   - **Quasilinear-Time Linear-Space Splitting (`§118.3`, `[P][C][R: HvH]`):** Proves `\Phi` and `\Psi` are nowhere differentiable on `\mathbb{Z}_2` (ruling out ordinary Newton precision doubling), gives binary-splitting evaluation in simultaneous **`O(t \log^2(2t))` bit operations and `O(t)` space** (chunked Harvey–van der Hoeven; verified across `4,214` exact tests per map through `t = 16,384`), and proves `\Phi_t` and exact endpoints `T^t(x)` are `\mathsf{NC}`-equivalent.
   - **Exact Finite-Horizon Online/Streaming Space (`§118.4`, `[P][C]`):** Proves a unified **Digit Entropy Lemma `(14)`** (`H(y \bmod \pi^k \mid K_l = k) = (\min(H_2(p), p\log_2 q) + o(1)) l`) across integer and carry-free rules, proving exact finite-cut ROBP/communication widths:
     $$\log_2 Q(l, s) = \min(\beta l, s) + o(l + s), \qquad \max_{l + s = t} \log_2 Q(l, s) = \frac{\beta}{1 + \beta}\, t + o(t),$$
     with **sharp constant `\beta_*/(1 + \beta_*) \approx 0.49118`** for `3x + d` (`p_* \in (0.6090, 0.6091)`) vs. **`p_F/(1 + p_F) \approx 0.43597`** for carry-free `\mathbb{F}_2[z]` (`H_2(p_F) = p_F`, `p_F \in (0.7729, 0.7730)`), **fast-killing** the naive `\beta_* t` finite-horizon streaming bound! Exact `R_l` and `\max Q` tables verified through `l, t = 18` across all `8` integer and polynomial rules.

---

## Elimination Filter & Open Gap Ledger

| Item | Verdict | Exact Status / Remaining Issue |
|---|---|---|
| Thin polynomial sampling stops at `\log_2 Y` | **FAST-KILL `[P]`** | Refuted for power descent (`\inf \theta = 0`, `§117.3`) and suffix mixing (`m+1..2m-1`, `§117.2`), while whole-word TV stays obstructed past `\log_2 Y`. |
| Bombieri–Vinogradov directly gives growing-modulus TV at level `1/2` | **FAST-KILL `[P]`** | Summing class maxima loses `\varphi(q)`; power-saving exceptional sets + Selberg shift-fusion transfer primes instead (`§117.5`). |
| Conditional carry-free `\mathbb{F}_2[z]` separates from integer Collatz inside `\mathsf{AC}^0[2]` | **FAST-KILL `[P]`** | Conditional multiplication by `1 + z` is nonlinear and keeps both forward and inverse last bits outside `\mathsf{AC}^0[2]`; separation occurs instead in `\mathsf{NC}^2` vs. open integer `\mathsf{NC}` and in online space constants `\beta_*/(1+\beta_*)` vs. `p_F/(1+p_F)`. |
| Infinite continuation rate `\beta_*` implies `\beta_* t` finite-horizon streaming space | **FAST-KILL `[P][C]`** | Residual merging caps finite cuts at `\min(\beta l, t - l)`, giving exact constant `\beta_*/(1 + \beta_*)`. |
| Arbitrarily slow descent on thin sets or `\Phi_t` complexity proves reach-`1` | **FAST-KILL `[P][C]`** | Persists across `3x - 1`, `3x + 5`, and `O(\log X)`-edit escaping rays (`F1/F2/F4/F6`); whole-orbit peak laws still require zero unbounded mass (`§117.6`). |
| Permanent structure theorems (`117.1–117.7`, `118.1–118.4`, `33`-family census, `t = 16,384` split & `R_l / \max Q` tables) | **SURVIVES as Candidate Dossier #25 `[P][C][R]`** | Queued for independent Stage-2 hostile refereeing before promotion. |
| Open gaps `[H]` | **`[H]`** | Unconditional vanishing of unbounded-orbit mass on squares/primes, fixed-power descent on `3^k \pm 1, 5^k`, integer `\Phi_t \in \mathsf{NC}` vs. `\mathsf{P}`-hardness, one-call literal forward `\mathrm{MOD}_3` projection, and exact finite-cut online constant for `5x + 1`. |
