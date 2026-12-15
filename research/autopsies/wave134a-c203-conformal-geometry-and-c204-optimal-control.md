# Wave 134A Autopsy: Continent 203 (Discrete Conformal Geometry, `p`-Modulus, BSST Square-Tilings, & Circle Packings) & Continent 204 (Optimal Control, Critical `\alpha_* = 1` Snell Envelope, & Zero-Sum Collatz Games)

> **Target:** `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**.
> **Outcome (`Tests 230–231`):** **FAST-KILLED AT GATE 0** as global proof engines for `Collatz.Conjecture` (`0` LOC Lean). **Stage-1 Permanent-Theory Candidate Dossier #68 banked** with full executable verification (`PASS`, `4.03 s`, `28,032 KiB` peak RAM under `ulimit -v 240000 && timeout 12s`).

---

## 1. Gate 0 Kill (Both Proposed Global Engines)

Both proposed global engines fail Gate 0 against the full control suite (`3+`, `3-`, `3d5`, `5+`, `CF1/CF13/CF31/CF35`, finite two-edit cycles, high swap above `2^{71}`, `O(\log X)` sparse escape, and the even-edge arrow reversal `2 \to 4`):

- **Discrete-Conformal / Resistance Engine (`Continent 203`, `Test 230`, `[P][C]`):**
  - Undirected graphs forget legal forward direction: redirecting only the arrow `2 \to 1` to `2 \to 4` plants a cycle avoiding `1` while leaving the entire simple undirected graph `G_N^+` **literally identical at every cutoff `N`**!
  - Even with legal even arrows intact, all bounded-offset perturbations (including `3-`, `3d5`, two-edit cycles, and `O(\log X)` sparse escape) obey the exact same `R_{\max}(G_N^+) = \Theta(1)` resistance diameter bound, high swaps leave any fixed prefix completely untouched, and unit-offset scaling conjugates `S_p`.
- **Optimal-Stopping / Control / Game Engine (`Continent 204`, `Test 231`, `[P][C]`):**
  - Fair parity coding gives conditional fairness only up to finite block horizon `H`; a single exceptional cycle or escaping ray carries zero fair measure, and `O(\log X)` sparse edits have zero spatial density.
  - Both `3+` and `3d5` share positive affine submartingale drift at `\alpha = 1`, `d'/d` conjugates alternating zero-sum games on `S_p`, and free/section modular games permit all-odd loops that have no positive-integer lift.

---

## 2. Stage-1 Banked Permanent Theory (Candidate Dossier #68)

### Continent 203 — Discrete Conformal Geometry, `p`-Modulus, BSST Square-Tilings, & Circle Packings (`Test 230`, `[P][C][R]`)

1. **Transience, Weighted `p`-Modulus, & Moving-Terminal Separation (`§203.1`):**
   - Proves **all six infinite fusion graphs `D_\infty^+, G_\infty^+` are electrically transient / hyperbolic** (explicit binary unit flow of energy `5/2`), proving exact band `p`-modulus scaling `(1)` for `w_e = (\max e)^{-\alpha}` (`\alpha < 1`: positive ray modulus for all `1 \le p < \infty`; `\alpha = 1`: `p = 1` only; `\alpha > 1`: `0` for all `p`).
   - Proves a sharp **moving-terminal dichotomy**: **`R(1, N) = \Theta(\log N)` on `D_N^+`** vs. **`R_{\max}(G_N^+) = \Theta(1)` on all five augmented families** (`3+, 3-, 3d5, 5+`, including bounded sparse edits via Fourier interpolation, plus a new two-scale Gray-averaging proof for `CF1`).

2. **Convergent Modular Resistances (`§203.2`) & Sharp First-Hit Tree Threshold (`§203.3`):**
   - Proves on `S_p` (`p \nmid 2qd`) via a uniform sub-exponential lazy-walk decay bound `O(\exp(-c t^{1/3}))` that **`R(0, d)`, `R_{\mathrm{mean}}`, and `R_{\max}` all converge to finite positive rational-walk Green constants** (hence Kirchhoff index `\Theta_q(p^2)`), without requiring a uniform spectral gap.
   - Proves on the infinite first-hit tree `\mathcal{T}_1` (`3+, 3-, 3d5`) with label conductances `w(y) = y^{-\alpha}` the **exact sharp threshold**
     $$\mathrm{Mod}_{p,w}(1, \infty) > 0 \quad \Longleftrightarrow \quad \alpha < 1$$
     simultaneously for **all `1 \le p < \infty`** (ruling out any `f(y) \le C/y` flow at `\alpha = 1` via shift-invariant fair-parity obstruction, and proving `\alpha < 1` via a self-contained Stationary Lemma `(T)` block flow; leaves only `[s, 1)` open for `5+`).

3. **Exact Order-`10` BSST Square-Tiling Obstruction (`§203.4`) & `10^{-18}`-Certified Circle Packings (`§203.5`):**
   - Proves terminals `1, N` are cofacial in all six families **iff `2 \le N \le 9`** (`(3,6),(4,8),(5,10)` force non-cofaciality for all `N \ge 10`), and via an exact two-sweep exclusion proves **the raw multiset of current magnitudes cannot tile the prescribed rectangle under ANY rearrangement** for `10 \le N \le 17` in `D^+` and ALL planar `G^+` prefixes `N \ge 10` (all five maximal planar prefixes `13, 11, 21, 13, 11` yield `0` compatible pairs). Supplies exact rational cylindrical tilings and Euclidean-refined rectangular dissections.
   - Certifies **8 Andreev–Koebe–Thurston circle packings** (`D_8, D_{12}, D_{16}` and all five maximal planar prefixes `3+_{13}, 3-_{11}, 3d5_{21}, 5+_{13}, \mathrm{CF1}_{11}`) with outward `10^{32}` integer intervals, proving relative radius width `< 10^{-17}`, **angular defects `< 2 \times 10^{-18}` radians**, and weighted contraction `< 99/100`.

---

### Continent 204 — Optimal Control, Critical `\alpha_* = 1` Snell Envelope, & Zero-Sum Collatz Games (`Test 231`, `[P][C][R]`)

1. **Integer Snell Envelopes & Critical `\alpha_* = 1` Early-Stopping Reversal (`§§204.1–204.2`):**
   - Solves exact finite-horizon & discounted optimal stopping for both multiplicative and hidden-start integer experiments (`(3)-(6)`), proving growing-horizon regimes (`V_\varnothing = 1` eventually if `\gamma m < 1`, `1 + o(1)` if `\gamma m = 1`, `(\gamma m)^H(1 + o(1))` if `\gamma m > 1`) and exact log-cost thresholds (`\mu_q` undiscounted vs. `\log(q/2)` terminal-discounted).
   - Proves the **exact `\alpha = 1` integer reversal**: for hidden starts under `3+`, **terminal stopping is strictly suboptimal already at horizon `H = 3`** (stopping on prefix `11` achieves `2787/2240 > 8321/6720`), and strictly beats both immediate and terminal stopping at `H = 8` for `3+` and `3d5` (while `3-` stops immediately at `0` and `5+` waits to `H`).

2. **Exact Linear Prophet Slope & Prophet-Inequality Failure (`§204.3`):**
   - Proves exact peak convolution `\mathbb{E}W_H = \sum_{j=0}^H s^j a_j b_{H-j}`, establishing for critical `q = 3, \alpha = 1`:
     $$\mathbb{E}W_H = a b(H + 1) + C + O((H+1)r^H), \qquad a b \in (0.1088143659, 0.1088143660),$$
     with identical linear expansion for integer blocks `\mathbb{E}\max_{t\le H} R_t`, whereas the adapted integer Snell value is `1 + O((1+H)(3/4)^H)` — proving **linear prophet-to-adapted failure** and proving the exact identity `a b = C_W(\frac34\log 3 - \log 2)` linking the slope to Dossier #23's Pareto-1 tail constant `C_W`.

3. **Stochastic Branch Control & Alternating Zero-Sum Residue Games (`§§204.4–204.5`):**
   - Proves exact branch-flip Bellman threshold **`\rho_c = \log_3 2 - 1/2 \in (0.130929753571, 0.130929753572)`** and KL-control threshold **`\delta_0 = 1 - H_2(\log_3 2) \in (0.050044472811, 0.050044472812)`**, exact Karp maximum-mean-cycle wrap/lift edit frontiers (`2^m, 3^m`), and bounded-offset section games (`5 \le p \le 61`).
   - Solves exact alternating zero-sum residue games with taxed zero-residue payoff `g_t(x, b) = b(1 - t\mathbf{1}_{x=0})`: proves uniform multiplicative-order lower bound `V_t \ge \frac12 - \frac{t}{2\operatorname{ord}_p(q/4)}` (attained at `(3,19), (5,17)`), simultaneous all-`t` positional strategies giving exact linear **`V_t = (1-t)/2 + t V_1`**, complete `5 \le p \le 61` departure census, exact `(5+, 11)` growth draw at `t = 14(1/2 - \log_5 2)`, and exact minimax reachability ranks for `\{0\}` and `\{0, d\}`.

---

## 3. Audit & Epistemic Summary

- **Verification:** C11 (`-O3 -Wall -Wextra -Wpedantic -Werror`) + exact-integer/Fraction/interval Python suite verified byte-for-byte across all `33` manifest entries (`PASS`) in `4.03 s` (`28,032 KiB` peak RSS) under `(ulimit -v 240000 && timeout 12s ...)`.
- **Lean Budget:** `0` LOC Lean (strict adherence to [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)).
- **Next Target:** Candidate Dossier #68 queued for cross-model Stage-2 refereeing; both conformal-resistance and optimal-control proof engines permanently retired (`Tests 230–231`).
