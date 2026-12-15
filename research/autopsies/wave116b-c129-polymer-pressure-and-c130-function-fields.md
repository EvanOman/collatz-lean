# Wave 116B Autopsy: Arithmetic Polymer Pressure & Cold-Edge Records (Continent 129) & General Function-Field Collatz / Mason–Stothers Acid Test (Continent 130)

**Status:** Fast-kill & permanent-theory audit completed (`0` LOC Lean per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Stage-1 Candidate Dossier #31 queued for independent Stage-2 cross-model refereeing.

**Scope:**
- **Continent 129 (`Test 156`):** Positive inverse Collatz tree `A_k = T_+^{-k}(1)` as a deterministic arithmetic branching random walk / directed polymer (`Z_k(\beta) = \sum_{v \in A_k} v^{-\beta}`, Gibbs measure `\mu_{k,\beta}`, overlap `q_{12}`, participation `Y_2`) — sharp extremal stopping-time record lower bound (`28.888743964887` steps/bit), whole-gap-block concentration, sharp penalized polymer free energy `U_\sigma(\beta)`, deterministic participation obstruction against `1 - b/\beta`, and exact certified data through depths `42, 56, 62, 404`.
- **Continent 130 (`Test 157`):** General polynomial-ring Collatz maps over `\mathbb{F}_q[t]` and `\mathbb{F}_q[[t]]` across all prime powers `q = p^r` — exact Haar balance & drift classification, complete degree-`1` theory, Frobenius-layer Mason–Stothers (`abc`) bound, universal negative-drift Haar-preserving simultaneous counterexample over every finite field `\mathbb{F}_q` (exponential primitive cycles + explicit Christol-algebraic automatic escape), critical `1+t+t^2` offset-divisor theorem, and exact arithmetic comparison with `\mathbb{Z}`.

---

## 1. Continent 129 — Arithmetic Polymer Pressure, Cold-Edge Records, & Deterministic Participation

### Verified Theorems & Certified Computations
1. **Exact-Count Lower Spectrum & Sharp `28.88874396` Record Lower Bound (`Theorem 129.1`, `Corollary 129.2`, `[P][C][R: Dossier #19 §3.3 / Lemma 19.1]` — conditional on Dossier #19 `Lemma 19.1`):**
   - For every `0 < p < p_*` (`p_* \approx 0.60908976792381`, `h(p_*) = 0`, `g = 1 - p_*\log_2 3 \approx 0.03461555826779`) and every integer sequence `s_k / k \to p`, `\liminf k^{-1}\log_2 \#\{v \in A_k : s(v) = s_k,\ q \nmid v\} \ge h(p)`.
   - Consequently, for `m_k = \min A_k` and `R(X) = \max\{\tau(x) : x \le X,\ \tau(x) < \infty\}`:
     $$0 \le \gamma = \liminf \frac{\log_2 m_k}{k} \le \limsup \frac{\log_2 m_k}{k} \le g, \qquad \limsup_X \frac{R(X)}{\log_2 X} = \frac{1}{\gamma}, \qquad \liminf_X \frac{R(X)}{\log_2 X} \ge \frac{1}{g} = 28.888743964887\ldots$$
     Moreover, for every fixed `c < 1/g`, every sufficiently large octave `(X/2, X]` contains polynomially many (`X^{h(p)/\alpha(p) - o(1)}`) terminating starts with clock `\ge c \log_2 X`. (Advances Dossier #18's `5.652` / Weaver's `9.935` all the way to the exact independent-model constant `1/g`.)
2. **Exact Unrestricted Pressure, Whole-Gap-Block Concentration, & Sharp Penalized Interpolation (`Lemma 129.3`, `Theorems 129.4–129.4a`, `Corollaries 129.5–129.5a`, `[P]`):**
   - Conditionally on Dossier #19 §3.3 / Lemma 19.1 (for the lower half, per Stage-2 erratum `E1`), proves `F(\beta) = A(\beta) = \log_2(2^{-\beta}(1 + q^{\beta-1}))` for all `\beta \le \beta_0 = \log_q(q/(q-1))` (including the entire negative axis, with entropy rate `h(p_\beta)` and exponentially decaying overlap `q_{12} \to 0`) and `F(1) = 0` for `q = 3`; the annealed eigenvalue `\Lambda_q(\beta)` never freezes, whereas the independent branching tree and Haar-a.e. profinite root freeze at `\beta_* \approx 1.4036799109675` (`q = 3`) / `0.8079746811710` (`q = 5`) onto `B(\beta) = \min_{\text{tangent}} = -\beta g` for `\beta \ge \beta_*`.
   - **`Lemma 129.3`** extends single-gap concentration to arbitrary `M`-gap block laws with `\max \nu \le Q^{-1}` (`\sup_x \Pr(X = x \bmod Q^n) = Q^{-n} 2^{o(n)}`), yielding **`Theorem 129.4`** (exact penalized upper bound with defect `E_{M,\beta}` on dense `M`-gap odd blocks) and **`Theorem 129.4a`**: under modified height `H_\sigma = k - L s + \sigma L D_M` (`0 \le \sigma \le 1`), the uniform profinite upper rate is **exactly** `U_\sigma(\beta) = \max\{B(\beta), -\beta[1 - L + \sigma L(1 - p_*)]\}`, so at `\sigma = 1` upper and lower bounds coincide at every `\beta \in \mathbb{R}` on the integer tree; restricting `D_M \le \epsilon k` (`Corollary 129.5`) recovers the full frozen pressure `B(\beta)` and multifractal spectrum `h((1-\alpha)/L)` on `[g, 1]`.
   - **`Corollary 129.5a`:** The single critical upper bound `\limsup k^{-1}\log_2 Z_k(\beta_*) \le -\beta_* g` implies `\log_2 m_k / k \to g`, `R(X)/\log_2 X \to 1/g`, and `F(\beta) = -\beta g` for all `\beta \ge \beta_*`.
3. **Deterministic Participation Obstruction (`Theorem 129.6`, `[P]`):**
   - On **any** deterministic finite energy landscape, `Y_2(k, \beta) = Z_k(2\beta)/Z_k(\beta)^2` can **never** converge pointwise on any open cold interval `\beta > b > 0` to `1 - b/\beta` (even along a common subsequence of depths): real-analyticity of `G(t) = \sum r_i^t` forces `G(2t)/G(t)^2 \to 1/m` exponentially. (**Fast-kills** literal pointwise deterministic convergence to Derrida–Spohn `1 - \beta_*/\beta`, while leaving averaged/random condensation and scaled-overlap laws open.)
4. **Certified Finite-Tree Data (`[C]`):**
   - Exact `|A_k|` through `k = 62` (`37,423,702`, `m_{62} = 242`); exact certified minima `m_k` through depth `404` (`m_{404} = 33,333,234`, plus isolated `m_{466} = 36,791,535`); exact unreduced GMP rationals for `Z_{42}(1..4)` (up to `12.58M`-bit numerator/denominator); and outward-rounded interval Gibbs/entropy/overlap/participation tables through `k = 56` across `17` quarter-step temperatures `\beta \in [0, 4]` (showing `Y_2` rising from `2\times 10^{-7}` at `\beta=0` to `0.580` at `\beta=2` and `0.952` at `\beta=4`).
   - **Coverage Barrier (`F1/F10`):** The `3x + 5` component rooted at `5` is `5 A_k` identically, preserving every normalized Gibbs observable (`H/k, Y_2, q_{12}, D_M`) at zero pressure margin while missing `4/5` of residue classes.

---

## 2. Continent 130 — General Function-Field Collatz Over `\mathbb{F}_q[t]` & the Mason–Stothers (`abc`) Acid Test

### Verified Theorems & Certified Computations
1. **Exact Haar Balance, Minimal Precision, & Degree-`1` Theory (`Theorems 130.1–130.2`, `[P]`):**
   - A mod-`P^b` table `T(f) = (m_c f + d_c)/P` preserves additive Haar measure iff `\sum_{c: y \equiv y_c \bmod P^{b-1+s_c}} Q^{s_c - 1} = 1` for every output `y`. For irreducible `P` of degree `e`, a constant-multiplier table can **never** combine negative drift with an increasing nonzero branch (`Q - 1 \ge e`; equality requires `q = 2, e = 1, d = 2`), making precision `b = 2` (`\bmod t^2`) minimal in characteristic `2`.
   - **`Theorem 130.2`:** For `P = t, m = at + b` (`a \ne 0`), every rational input regular at `0` is eventually periodic with rational digit series, and all high cycles are classified explicitly; yet for every `q > 2`, even canonical negative-drift offsets produce arbitrarily high cycles.
2. **Mason–Stothers (`abc`) Frobenius-Layer Bound (`Theorem 130.3`, `[P]`):**
   - For any polynomial cycle of minimum degree `n > d_{\max}` with largest common `p`-power factor `J` of `(S, \text{multiplicities in } M)`:
     $$n \le J(e + r_M - 1) + \max_{i: d_i \ne 0}(\deg d_i - \deg m_i).$$
   - Thus Mason–Stothers proves **finitely many primitive cycles in every bounded Frobenius layer `J \le J_0`** — but fails uniformly as `J \to \infty`.
3. **Universal Negative-Drift Haar-Preserving Counterexample Over Every Finite Field (`Theorem 130.4`, `[P][C]`):**
   - Over **every** finite field `\mathbb{F}_q` (`p = 2` and every odd `p`), ONE explicit mod-`t^2` table with standard zero branch, unit multipliers, preserved additive Haar measure (independent uniform digits!), strictly negative drift (`\Delta = -1 + 3/q^2` for `p = 2`; `-1 + 2p/q^2` for odd `p`), and upward branches simultaneously admits:
     1. **Exponentially many primitive polynomial cycles** along unbounded periods (`(2^n - 2^{n/2})/n` at period `8n` for `p = 2`; `2^{(K-1)/2}` at period `pK` for odd `p`, all with `J = S` defeating `Theorem 130.3` completely), AND
     2. **An explicit escaping polynomial** (`5889` in `p = 2`, `1 + t^{p+1}` in odd `p`) with nonperiodic **Christol-algebraic (`p`-automatic)** digit series obeying the exact Frobenius equation `R = z^u - z^l + z^l R^p` (exact `p`-kernel sizes `11, 8, 5` verified through `8,192` coefficients and `128\times 128` Hankel ranks).
   - **Fast-kills** any blanket deduction from `{Haar preservation + independent uniform digits + negative drift + unconditional abc}` to finite cycles or bounded orbits, and refutes the polynomial analogue of automatic-escape impossibility (while banking the residual sublinear-degree obstruction `o(n)`).
4. **Critical Automatic Escape & Exact Offset-Divisor Test (`Theorem 130.5`, `[P][C]`):**
   - For critical `q = 2, m = 1 + t + t^2`, the automatic itinerary `\prod_{j\ge 0} 1^{2^j}(110)^{2^j}` has a polynomial input **iff** `d_0 = (1+t^2)(1+t+t^3)` divides `d` (mask `39`, start `19`, kernel size `12`; fails at `d = 1`, where start `71` reaches degree `3,304` at step `16,384` with `\ge 982` distinct kernel sections, left open).
5. **Exact Structural Gulf Between `\mathbb{F}_q[t]` and `\mathbb{Z}` (`[P]`):**
   - Every Frobenius escape relies on `(1 + t^a)^{p^j} = 1 + t^{a p^j}`, giving **linear** `t`-adic precision matching the entire `p^j`-step block; over `\mathbb{Z}`, `v_2(3^{2^j} - 1) = j + 2` supplies only **logarithmic** precision in the run length, destroying the carry-free return margin.

---

## 3. Elimination Filter Verdict & Open Gaps

- **Fast-Killed Proposals (`Tests 156–157`):**
  1. Annealed `q`-adic eigenvalue `\Lambda_q(\beta)` freezes or turns `Z_k/\Lambda^k` into a Biggins martingale at `a = 1` (`[P]` rejected: `A(\beta)` is strictly convex everywhere; `Z_k/\Lambda^k` is non-constant on a singleton).
  2. Pointwise deterministic convergence `Y_2(k, \beta) \to 1 - b/\beta` on an open cold interval (`[P]` rejected by `Theorem 129.6`).
  3. Normalized Gibbs / polymer pressure data on `A_k` certifies universal integer coverage (`[P]` rejected: `3x + 5` component `5 A_k` is identical at zero margin).
  4. Constant-multiplier irreducible `P` in `\mathbb{F}_q[t]` yields a negative-drift degree-increasing Collatz analog (`[P]` rejected: `Q - 1 \ge e`).
  5. `{Haar preservation + independent uniform digits + negative drift + unconditional Mason–Stothers abc}` rules out infinite cycles or `p`-automatic escapes in `\mathbb{F}_q[t]` (`[P][C]` rejected across every `\mathbb{F}_q` by `Theorem 130.4`).
- **Remaining Open Gaps:**
  1. Bounding the unmodified (`\sigma = 0`) contribution of dense odd blocks `D_M > \epsilon k` on the fixed cut integer tree `A_k` (specifically `\limsup k^{-1}\log_2 Z_k(\beta_*) \le -\beta_* g`, which by `Corollary 129.5a` would settle `\log_2 m_k/k \to g` and `R(X)/\log_2 X \to 28.88874396\ldots`).
  2. Resolving depth-averaged / random 1-RSB condensation and the logarithmic shift `c \log k` of `m_k` on `A_k`.
  3. Deciding the critical `d = 1` binary map (`m = 1+t+t^2`, start `71`) and the `7, 3` unit-offset negative-drift binary table.
