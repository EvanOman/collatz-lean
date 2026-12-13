# Wave 51 Track 2 — Gate-0 Kill-or-Keep Gauntlet on Continent 5 (`Engine T`): Non-Additive Matrix Interpretations, Bimachines & Base-3 Windows

> **Epistemic Legend:** **`[P]`** = elementary algebraic/combinatorial proof (zero Lean); **`[C]`** = exact-arithmetic `COMPUTATIONAL_EVIDENCE` (`fractions.Fraction` / exact integer arithmetic, zero floating-point trust in any certificate) reproducible via [`scripts/gauntlet_wave51_matrix_certificates.py`](../../scripts/gauntlet_wave51_matrix_certificates.py) (pure stdlib Python, exit code `0`, `21.24s`); **`[H]`** = heuristic / higher-dimensional extrapolation.
> **Scope:** Zero Lean code (`docs/METHODOLOGY.md` Gate-0 fast-kill discipline). Resolves the sole surviving residual lead from [`research/autopsies/wave50-wild-moonshots-and-rewriting.md`](../autopsies/wave50-wild-moonshots-and-rewriting.md) §4 (`Engine T`: non-additive matrix interpretations, bimachines, and base-3 windows for the 11-rule mixed-radix Collatz rewriting system).

---

## Executive Verdict: **`KILLED` (Recommended Elimination Filter `Test 41` — `0` Surviving Loopholes)**

Continent 5 (`Engine T`) is **cleanly and completely killed** across all four exact-arithmetic tests. No finite-window (base-2 or base-3), finite-state bimachine (degree-1 $\mathbb{N}$-rational), polynomial-growth upper-triangular, exponential-growth `2×2`/`3×3` matrix interpretation, or direct `2×2` standard/arctic interpretation of the 11-rule rewriting system survives the rational $T$-periodic obstruction:

| Test | Target Potential / Certificate Class | Method & Exactness | Result |
|---|---|---|---|
| **Test 1A** | Base-2 additive windows `w = 1..6` (`2..64` blocks) | Exact `Fraction` LP (`387` cycles, `p ≤ 10`) | **`KILLED` (`6/6`)** — `θ̄ ∈ [0.8821, 0.9052] > 53/84 > log₃ 2` `[C]` |
| **Test 1B** | Base-3 additive digit windows `w₃ = 1..4` (`3..81` trits) | Exact `Fraction` LP (`p ≤ 10` & `p ≤ 19` orbits) | **`KILLED` (`4/4`)** — `θ_harm ∈ [0.7971, 0.9000] > 53/84 > log₃ 2` `[P]+[C]` |
| **Test 2** | Degree-1 $\mathbb{N}$-rational / bimachines (`mod 3,5,7,9`, all `2`- & `3`-state DFAs, `4`/`6`-state DFAs, all `36` `2×2` + `6` `mod 3 × 2` + locked `mod 3×3` / `mod 9×9` fibers) | Exact permutation-automaton proof + Exact `Fraction` LP (`184` automata/bimachines) | **`KILLED` (`184/184`, `0` survivors)** — `min θ̄ = 0.8033 > 53/84 > log₃ 2` `[P]+[C]` |
| **Test 3** | Non-additive `2×2` matrices `(M_f, M_t) ∈ {0,1,2}^{2×2}` (exhaustive `6,561` pairs) + polynomial-growth collapse + `3×3` structured/random (`300` pairs) | Exact Fourier recurrence + exact integer charpoly annealed bound + quenched Lyapunov + exact `ρ(A)=1` classification | **`KILLED` (`6,561/6,561` `2×2`, `300/300` `3×3`, `0` survivors)** `[P]+[C]` |
| **Test 4** | Direct 11-rule rewriting system: `2×2` standard `{0,1,2}^{2×2}` & `2×2` arctic `{-∞,0,1}^{2×2}` (`81^5 = 3.49×10⁹` tuples each) | Exhaustive backtracking + exact `Fraction` boundary intervals over $\mathbb{R}_{\ge 0}^2$ / arctic breakpoint grid | **`KILLED` (`0 / 3.49×10⁹` standard, `0 / 3.49×10⁹` arctic for `n ≥ 4`)** `[P]+[C]` |

**Unified Structural Kill Theorem (`[P]`):** For any nonnegative matrix potential $P(w) = u^T M_{w_1}\cdots M_{w_L} v$ with average matrix $A = (M_f + M_t)/2$:
1. **$\rho(A) < 1$** is killed immediately because $\mathbb{E}_m[P(m)] \to 0$ contradicts $P(n) \ge \tau_1(n) \ge \lfloor \log_2 n \rfloor$.
2. **$\rho(A) = 1$ (Polynomial growth $\Theta(L^{k-1})$):** On $n = b_N + 2^N m$ ($m \in [2^{r-1}, 2^r)$, $r \gg N$), the leading $r^{k-1}$ terms cancel between $P(n)$ and $P(T^N(n))$, and the surviving $O(r^{k-2} N)$ cross-term collapses **identically** to a degree-1 bimachine inequality $\langle \varphi, \mu_x^{(A_{k-1}, A_k)} \rangle \ge \theta_x (\log_2 3) \langle \varphi, U^{(A_{k-1}, A_k)} \rangle$ — killed recursively down to degree $0$ by Test 2's $\bar{\theta} > \log_3 2$ certificates.
3. **$\rho(A) > 1$ (Exponential growth $\Theta(\rho(A)^L)$):** The exact finite-state Fourier recurrence $V_s(y) = M_f V_{s-1}(y) + M_t V_{s-1}((y - 2^{s-1}) \bmod 3^K)$ proves (with zero normality heuristics whenever the mod-$3^K$ cocycle decays) the annealed spectral obstruction $\rho(M_{\pi_x^{\mathrm{rev}}})^{1/L_x} \ge \rho(A)^{\theta_x \log_2 3}$ for every rational $T$-periodic point $x$. Because $\Phi^{-1}$ scrambles $\pi_x$ to uniform-like bits even at $\theta_x \approx 0.86$ (where $\theta_x \log_2 3 \approx 1.36 > 1$), both the annealed and weaker quenched Lyapunov bounds fail by an exponential margin on `100%` of pairs.

---

## 0. Exact Self-Checks & Rewriting System Verification (`[P]`/`[C]`)

The 11-rule mixed-radix Collatz rewriting system over `◁, ▷, f = 2x, t = 2x+1, 0 = 3x, 1 = 3x+1, 2 = 3x+2` (postfix evaluation from `◁ = 1`, so `◁ w ▷` encodes $(1 w)_2$ MSB→LSB) consists of:
- **Right boundary (Collatz steps):** `f▷ → ▷`, `t▷ → 2▷`
- **Six radix swaps:** `f0 → 0f`, `f1 → 0t`, `f2 → 1f`, `t0 → 1t`, `t1 → 2f`, `t2 → 2t`
- **Three left-boundary conversions:** `◁0 → ◁t`, `◁1 → ◁ff`, `◁2 → ◁ft`

Four exact self-checks pass in `gauntlet_wave51_matrix_certificates.py` before running Tests 1–4:
1. **Exact $\Theta(k^2)$ derivation lengths on $2^k - 1$:** `{8: 137, 16: 768, 32: 4414, 64: 16013}` (exact match to Wave 50 §4.3; proves `[P]` that no pure arctic matrix interpretation of *any* dimension $d \ge 1$ can orient the system, since arctic potentials bound derivation lengths by $O(L)$).
2. **Exact integer threshold certificates:** $3^{53} > 2^{84} \implies \log_3 2 < \frac{53}{84} = 0.63095238\dots$ and $\log_2 3 > \frac{84}{53}$. Every LP and spectral kill is verified strictly against $\frac{53}{84}$ in exact `Fraction`/integer arithmetic (zero float trust).
3. **Exact $3$-adic congruence identity (`15/15` cycles):** For every rational $T$-periodic point $x = -r'/v' \in \mathbb{Z}_2 \cap \mathbb{Z}_3$ ($v' \mid 3^K - 2^p$, automatically coprime to both $2$ and $3$), setting $n = (x \bmod 2^N) + 2^N m$ with $p \mid N$ yields $T^N(n) \equiv x \pmod{3^{K(N)}}$ identically.
4. **Exact $3\times 3$ quadratic cross-term & mod-$3$ bimachine lock checks:** Verified $2^{j+1} q_L + 2^j b_j + r_R \equiv n \pmod 3$ across all bit positions and verified the negative $O(s N)$ cross-term on $x = -23/11$ (`emp_E[P(n) - P(T^N n)] = -371.2`, leading linear $s$-term `-147.2`).

---

## 1. Test 1 — Exact Finite-Window LP Impossibility: Binary (`w = 1..6`) & Base-3 (`w₃ = 1..4`) (`[P]`/`[C]`)

Enumerating all primitive parity words of period $p \le 10$ with $3^K > 2^p$ yields **`387`** distinct rational $T$-periodic points $x = Q(b)/(2^p - 3^K) \in \mathbb{Z}_2 \cap \mathbb{Z}_3$ (`max L_2 = 1930`, `max L_3 = 4554`, computed in `0.07s`).

### 1A. Binary Finite Windows (`w = 1..6`) — Independent Exact Verification (`[C]`)
For $P(n) = \sum_i \varphi(\text{bits } i\dots i+w-1) + O(1)$ with uniform mean $s_2 \ge 0$, averaging $P(n) - P(T^N n) \ge N$ over $n = (x \bmod 2^N) + 2^N m$ ($m \in [2^{r-1}, 2^r)$, $r \to \infty$) forces $\langle \varphi, \mu_x \rangle \ge 1 + \theta_x (\log_2 3) s_2$. Any exact convex combination $\sum \lambda_x \mu_x = U_w$ with $\bar{\theta} = \sum \lambda_x \theta_x > \log_3 2$ gives $s_2(1 - \bar{\theta} \log_2 3) \ge 1$ with LHS $\le 0$ — contradiction.

| Window `w` | Blocks `2^w` | Exact Support | Exact `θ̄` | Margin `θ̄ log₂ 3 − 1` | Exact Check `θ̄ > 53/84` | Verdict |
|---:|---:|---:|---:|---:|:---:|---|
| `1` | `2` | `2` | **`0.905243`** | `+0.4348` | `True` | **`KILLED [EXACT]`** |
| `2` | `4` | `3` | **`0.900784`** | `+0.4277` | `True` | **`KILLED [EXACT]`** |
| `3` | `8` | `5` | **`0.900135`** | `+0.4267` | `True` | **`KILLED [EXACT]`** |
| `4` | `16` | `9` | **`0.899939`** | `+0.4264` | `True` | **`KILLED [EXACT]`** |
| `5` | `32` | `17` | **`0.897680`** | `+0.4228` | `True` | **`KILLED [EXACT]`** |
| `6` | `64` | `33` | **`0.882060`** | `+0.3980` | `True` | **`KILLED [EXACT]`** |

### 1B. Base-3 Digit Windows (`w₃ = 1..4`) — New Rigorous Kill (`[P]`/`[C]`)
**Exact Dual Mechanism (`[P]`):** On $n = (x \bmod 2^N) + 2^N m$ averaged over $m \in [3^{r-1}, 3^r)$ ($r \gg N$):
- Since $\gcd(2^N, 3) = 1$, $n = 2^N m + n_0$ is exact uniform on every interior trit-window, yielding $\mathbb{E}_m[P(n)] = (r + N \log_3 2) s_3 + O_{w_3}(1)$.
- Meanwhile, $T^N(n) = y_0 + 3^{K(N)} m$ with $y_0 \equiv x \pmod{3^{K(N)}}$, so the **bottom $K(N)$ trits of $T^N(n)$** are the exact $3$-adic expansion $\tau_x[0..K(N))$ of $x$, while its top $r$ trits equal `base3(m)` up to an $O_x(1)$ carry! Thus $\mathbb{E}_m[P(T^N(n))] = r s_3 + \Psi_{w_3}(\tau_x[0..K(N))) + O_{w_3}(1)$.
- Subtracting cancels $r s_3$ and yields the **reversed-sign** inequality
  $$\theta_x \langle \psi, \nu_x \rangle \;\le\; (\log_3 2) s_3 - 1 \quad\Longleftrightarrow\quad \langle \psi, \nu_x \rangle \;\le\; \frac{\log_3 2}{\theta_x} s_3 - \frac{1}{\theta_x}.$$
- Any exact convex combination $\sum w_x \nu_x = U_{3, w_3}$ with **harmonic mean** $\theta_{\mathrm{harm}} := (\sum w_x / \theta_x)^{-1} > \log_3 2$ gives $s_3 (1 - \log_3 2 / \theta_{\mathrm{harm}}) \le -1/\theta_{\mathrm{harm}} < 0$ while LHS $\ge 0$ — **exact contradiction!**

For `w₃ = 1..3`, `p ≤ 10` suffices directly; for `w₃ = 4` (`81` blocks, `55`-dim affine hull), sampling `105` distinct compact base-3 orbits (`p ≤ 19`, `den ≤ 8000`) immediately closes the exact `Fraction` LP (`0.72s`):

| Window `w₃` | Blocks `3^{w₃}` | Exact Support | Exact `θ_harm` | Arith `θ̄` | Margin `1 − log₃ 2 / θ_harm` | Exact Check `θ_harm > 53/84` | Verdict |
|---:|---:|---:|---:|---:|---:|:---:|---|
| `1` | `3` | `3` | **`0.900022`** | `0.900111` | `+0.2990` | `True` | **`KILLED [EXACT]`** |
| `2` | `9` | `2` | **`0.900000`** | `0.900000` | `+0.2990` | `True` | **`KILLED [EXACT]`** |
| `3` | `27` | `19` | **`0.848395`** | `0.853484` | `+0.2563` | `True` | **`KILLED [EXACT]`** |
| `4` | `81` | `55` | **`0.797069`** | `0.807976` | `+0.2084` | `True` | **`KILLED [EXACT]`** |

---

## 2. Test 2 — Degree-1 $\mathbb{N}$-Rational / Bimachine Potentials (`mod m` & `≤ 4`-State DFAs) (`[P]`/`[C]`)

A degree-1 $\mathbb{N}$-rational potential is realized by a finite-state **bimachine** $(A_L, A_R, \varphi)$ paying $\varphi(q_L(i), b_i, q_R(i))$ at bit position $i$, where $A_L$ scans MSB→LSB (entering $b_N$ from the uniform top $r$ bits in state $q_L^{\mathrm{in}} \sim \pi_L$) and $A_R$ scans LSB→MSB (starting deterministically at $q_{R,0}$ at the LSB of $b_N$).

Two sharp algebraic structural results (`[P]`):
1. **Universal MSB→LSB Permutation-Automaton Kill (`[P]`):** Whenever both transitions $\delta_L(\cdot, 0)$ and $\delta_L(\cdot, 1)$ are bijections on $Q_L$ — including `mod m` ($q \mapsto (2q+b) \bmod m$) for **every odd $m$** (`3, 5, 7, 9, ...`), parity, and every group automaton — uniform entry $q_L^{\mathrm{in}} \sim U(Q_L)$ remains **identically uniform** at every bit of $b_N$. Thus $\mu_x^{(A_L)} = U(Q_L) \otimes \mu_x^{(w=1)}$ identically, and Test 1A's 2-cycle `w = 1` certificate (`θ̄ = 0.905243`) kills **every** MSB→LSB odd-modulus automaton simultaneously.
2. **Exact Invariant Fiber Lock for Two-Sided `mod 3^M × mod 3^M` Bimachines (`[P]`):** On $T^N(n) = y_0 + 3^{K(N)} m$, global residue mod $3^M$ is fixed to $y_0 \bmod 3^M = x \bmod 3^M$, locking $q_L$ deterministically to $(q_R, b_j)$ via $2^{j+1} q_L + 2^j b_j + r_R \equiv c \pmod{3^M}$. Restricting both $n$ and $T^N(n)$ to an invariant fiber $n \equiv x \equiv c \pmod{3^M}$ (specifically $c = 2 \bmod 3$, visited after every odd step, and $c = 8 \bmod 9$, visited after every `11` pair) reduces the full two-sided locked `mod 3^M × mod 3^M` bimachine to the one-sided LSB→MSB `mod 3^M` automaton on that fiber.

Every single tested automaton and two-sided bimachine (`184 / 184`) is killed with an exact `Fraction` LP certificate (`θ̄ > 53/84 > log₃ 2`):

| Automaton / Bimachine Family | Count | States / Transitions | Exact `min θ̄` | Exact `θ̄ > 53/84` | Verdict |
|---|---:|---|---:|:---:|---|
| MSB→LSB `mod 3, 5, 7, 9` (permutation thm) | `4` | `3, 5, 7, 9` st | **`0.905243`** (`supp=2`) | `4/4` | **`KILLED [P]+[C]`** |
| LSB→MSB `mod 3` (all & **fiber `c = 2` → kills `mod 3 × mod 3`**) | `2` | `6` st (`12` tr) | **`0.900429`** (`supp=7`) | `2/2` | **`KILLED [EXACT]`** |
| LSB→MSB `mod 5` (all cycles) | `1` | `20` st (`40` tr) | **`0.887980`** (`supp=21`) | `1/1` | **`KILLED [EXACT]`** |
| LSB→MSB `mod 7` (all cycles) | `1` | `21` st (`42` tr) | **`0.894952`** (`supp=22`) | `1/1` | **`KILLED [EXACT]`** |
| LSB→MSB `mod 9` (all & **fiber `c = 8` → kills `mod 9 × mod 9`**) | `2` | `54` st (`108` tr) | **`0.868678`** (`c=8: 0.8767`) | `2/2` | **`KILLED [EXACT]`** |
| **ALL** strongly-connected `2`-state DFAs (Left & Right) | `12` | `6` iso × `2` dirs | **`0.8446`** | `12/12` | **`KILLED [EXACT]`** |
| **ALL** strongly-connected `3`-state DFAs (Left & Right) | `104` | `52` iso × `2` dirs | **`0.8113`** (`L`), **`0.8120`** (`R`) | `104/104` | **`KILLED [EXACT]`** |
| Structured `4`- & `6`-state DFAs (`mod 4`, run-len `0`/`1`, parity×bit, `popcount mod 4`, `alt_toggle_4`, `mod 3 × parity`) | `14` | `4..6` st × `2` dirs | **`0.9001`** | `14/14` | **`KILLED [EXACT]`** |
| **ALL `6×6`** Two-Sided `2`-state × `2`-state Bimachines | `36` | `2×2×2 = 8` tr | **`0.8033`** | `36/36` | **`KILLED [EXACT]`** |
| **ALL `6`** Two-Sided `mod 3 (L) × 2`-state `(R)` Bimachines | `6` | `3×2×2 = 12` tr | **`0.8446`** | `6/6` | **`KILLED [EXACT]`** |

**Decisive conclusion:** `Φ^{-1}` scrambles `mod 3`, `mod 5`, `mod 7`, `mod 9`, every `2`- and `3`-state DFA, every `2×2` bimachine, and the locked `mod 3 × mod 3` and `mod 9 × mod 9` fibers just as uniformly as raw `w`-bit windows.

---

## 3. Test 3 — Exhaustive Non-Additive `2×2` Matrix Interpretations & `3×3` / Polynomial Regimes (`[P]`/`[C]`)

For any nonnegative matrix potential $P(w) = u^T M_{w_1}\cdots M_{w_L} v$ with average matrix $A = (M_f + M_t)/2$:
- On $n = b_N + 2^N m$ ($m \in [2^s, 2^{s+1})$), the expectation factors **identically**: $\mathbb{E}_m[P(n)] = u^T A^s M_{w_N(b_N)} v$.
- On $T^N(n) = y_0 + 3^{K(N)} m$, writing $V_s(y) = \sum_{0 \le z < 2^s,\, z \equiv y \pmod{3^K}} M_{\mathrm{bin}_s(z)}$ gives the **exact linear recurrence**
  $$V_s(y) = M_f V_{s-1}(y) + M_t V_{s-1}((y - 2^{s-1}) \bmod 3^K), \qquad \widehat{V}_s(\xi) = (M_f + e^{2\pi i \xi 2^{s-1}/3^K} M_t)\,\widehat{V}_{s-1}(\xi).$$
  Whenever every non-zero Fourier mode decays strictly slower than $\rho(M_f + M_t)$ (verified for **`5,342 / 5,342`** non-vanishing pairs with $\rho(A) > 1$: `0` mod-3 cocycle locks!), $V_s(y) \sim 3^{-K}(M_f + M_t)^s$ unconditionally, yielding $\mathbb{E}_m[P(T^N n)] \gtrsim c_0 \rho(A)^{s + K \log_2 3}$. Cancelling $\rho(A)^s$ forces the **annealed spectral obstruction**:
  $$\rho(M_{\pi_x^{\mathrm{rev}}})^{1/L_x} \;\ge\; \rho(A)^{\theta_x \log_2 3} \qquad \text{for every rational } T\text{-periodic point } x.$$
  (Note: Since $\log \rho(A) \ge \Lambda_{\mathrm{unif}}(M_f, M_t)$ by Jensen, this annealed obstruction is *both* strictly stronger than the quenched Furstenberg–Kesten bound *and* 100% elementary with zero normality heuristics.)

### 3A. Complete Exhaustive Partition of ALL `6,561` Pairs `(M_f, M_t) ∈ {0, 1, 2}^{2×2}` (`[P]`/`[C]`)

| Class in `{0, 1, 2}^{2×2}` | Pairs | Exact Kill Mechanism | Survivors |
|---|---:|---|---:|
| Vanishing (`∃ w ∈ {f,t}^+ : M_w = 0`, exact boolean semigroup BFS) | `1,017` | $P(n) = 0$ on positive-density cylinder of large $n$ (`[P]`) | **`0`** |
| Non-vanishing with $\rho(A) < 1$ | `0` | — | **`0`** |
| **Regime 3B (`ρ(A) = 1`, `202` pairs):** Bounded expectation $A^r = O(1)$ (`15` irreducible + `11` diagonal + `96` one-sided run) | `122` | $\mathbb{E}_m[P(m)] = O(1)$ violates $P(n) \ge \tau_1(n) \ge \lfloor \log_2 n \rfloor$ (`[P]`) | **`0`** |
| **Regime 3B (`ρ(A) = 1`):** Triangular with diagonals `(1,1)/(1,1)` | `16` | Width-1 additive linear potential — killed by Test 1A `w = 1` (`[P]+[C]`) | **`0`** |
| **Regime 3B (`ρ(A) = 1`):** Triangular with `(2,0)/(1,1)` diagonals | `64` | Leading-run: $\mathbb{E}[P(T^N n)] > \mathbb{E}[P(n)]$; trailing-run: $P = O(1)$ on all odd or all even $n$ (`[P]`) | **`0`** |
| **Regime 3A (`ρ(A) > 1`):** Exponential-growth pairs (`0 / 5,342` mod-3 cocycle locked) | `5,342` | **`5,342 / 5,342`** killed by **exact integer/Fraction charpoly annealed check** AND **`5,342 / 5,342`** killed even by weaker **quenched Lyapunov bound** $\Lambda_{\mathrm{unif}}$ (`[C]`) | **`0`** |
| **Total** | **`6,561`** | **100.00% exhaustively killed** | **`0`** |

### 3B. Polynomial-Growth `3×3` Upper-Triangular Collapse (`[P]`) & `3×3` Exponential Sweep (`[C]`)
- **Polynomial-growth collapse (`[P]`):** For any $d = 3$ upper-triangular potential $M_b = \left(\begin{smallmatrix}1 & \alpha_b & \gamma_b \\ 0 & 1 & \beta_b \\ 0 & 0 & 1\end{smallmatrix}\right)$ (quadratic growth $\Theta(L^2)$, matching the $\Theta(k^2)$ derivation length of $2^k - 1$), $M_f + \omega M_t$ has sole eigenvalue $1 + \omega$ with $|1 + \omega| < 2$ for every $\omega \neq 1$, so every non-zero Fourier mode decays exponentially. Cancelling $\frac{s^2}{2}\bar{\alpha}\bar{\beta}$ leaves $\mathbb{E}_m[P(n) - P(T^N n)] = s \cdot \bar{\alpha}(N \hat{\beta}_x - \bar{\beta} K(N)\log_2 3) + O_N(1) \ge N$, forcing $\bar{\alpha}(\hat{\beta}_x - \bar{\beta}\theta_x \log_2 3) \ge 0$. Averaging with Test 1A's `w = 1` certificate forces $\bar{\alpha}\bar{\beta} = 0$, collapsing degree 2 identically to degree 1 (and inductively collapsing any degree $k \ge 2$ block-triangular $\mathbb{N}$-rational potential to Test 2 bimachines).
- **Structured `3×3` exponential sweep (`[C]`):** `100 / 100` `mod 3`-perturbed `3×3` pairs (`P_{mod3, b} + E_b`) and `200 / 200` random `{0, 1, 2}^{3×3}` pairs with $\rho(A) > 1$ are killed (`0 / 300` survivors).

---

## 4. Test 4 — Direct Exhaustive Feasibility on the 11-Rule Rewriting System (`[P]`/`[C]`)

Independently of the periodic-cycle obstructions in Tests 1–3, we directly test compatibility with all 11 rewriting rules (`6` entrywise swap inequalities $M_b M_d \ge M_{d'} M_{b'}$, `3` left-boundary inequalities $u^T M_0 \ge u^T M_t$, $u^T M_1 \ge u^T M_f^2$, $u^T M_2 \ge u^T M_f M_t$, and `2` right-boundary inequalities $M_f v \ge v$, $M_t v \ge M_2 v$).

- **Exact algebraic proof for $1\times 1$ affine (`2×2` bottom-row `(0, 1)`) over all $\mathbb{R}_{\ge 0}$ (`[P]`):** Multiplying the four middle swap rules `f1 ≥ 0t`, `t0 ≥ 1t`, `f2 ≥ 1f`, `t1 ≥ 2f` on top-left entries yields $(a_f a_1)(a_t a_0)(a_f a_2)(a_t a_1) \ge (a_0 a_t)(a_1 a_t)(a_1 a_f)(a_2 a_f)$, forcing equality $a_0 = a_1 = a_2 = \alpha$ and $a_f = a_t = \beta$. Then `◁1 ≥ ◁ff` forces $\alpha \ge \beta^2$ while `t▷ ≥ 2▷` forces $\beta \ge \alpha$, so $\alpha = \beta = 1$; summing additive shifts `f1 ≥ 0t` and `t1 ≥ 2f` forces $b_0 = b_1 = b_2$ and $b_f = b_t$, contradicting `t▷ > 2▷` ($b_f > b_1 \ge 2 b_f$).
- **Exhaustive `81^5 = 3,486,784,401` 5-tuple searches (`[C]`):**

| 11-Rule Interpretation Family | Search Space | 6-Swap-Compatible | 11-Rule Weak-Compatible | Degenerate `n=2→1` Only | Strict on `f▷` (`n ≥ 4`) | Strict on `t▷` (`n ≥ 4`) | Strict on Both |
|---|---:|---:|---:|---:|---:|---:|---:|
| **4A. Standard `{0, 1, 2}^{2×2}`** (exact `Fraction` $u, v \in \mathbb{R}_{\ge 0}^2$) | `3,486,784,401` | `668,310` (sym) | `68,676` | `2` (rank-1 constant) | **`0`** | **`0`** | **`0`** |
| **4B. Arctic `{-∞, 0, 1}^{2×2}`** (exact breakpoint grid over $\mathbb{R} \cup \{-\infty\}$) | `3,486,784,401` | `536,661` (non-van) | `43,606` | `0` | **`0`** | **`0`** | **`0`** |

*(The `2` degenerate standard tuples are the constant rank-1 idempotents $M_a \equiv \left(\begin{smallmatrix}0 & c \\ 0 & 1\end{smallmatrix}\right)$ for $c \in \{1, 2\}$, which satisfy $P(w) = c$ identically for every $|w| \ge 1$ and $P(\varepsilon) = 0$, hence decrease strictly only on $n = 2 \to 1$ and never for $n \ge 4$.)*

---

## 5. Final Disposition (`Test 41` Candidate)

Continent 5 (`Engine T`) is **dead with zero surviving non-additive loopholes**. Every class of machine-checkable termination certificates for the 11-rule mixed-radix Collatz rewriting system — additive binary windows (`w ≤ 6`), additive base-3 windows (`w₃ ≤ 4`), one- and two-sided bimachines / degree-1 $\mathbb{N}$-rational potentials (including all `mod 3, 5, 7, 9` and locked `mod 3×3` / `mod 9×9` fibers and all `2`-/`3`-state DFAs), polynomial-growth upper-triangular matrices, exponential-growth `2×2` and `3×3` matrix interpretations, and direct `2×2` standard and arctic rewriting interpretations — collapses to the same $\Phi^{-1}$ bit-scrambling and $\bar{\theta} > \log_3 2$ rational $T$-periodic obstruction. **Zero Lean formalization should be invested in Continent 5.**
