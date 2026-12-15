# Wave 101A Synthesis & Autopsy — `ε(B) ≪ B^{-α}` Exponent Walls (`c_B ≤ \ln 3 - \frac{4}{3} \ln 2`, Sparse-Edit `B^{-g}` Transfer, Fixed `O(\ln X)`-Edit Countermodel) & Typical Macroscopic-Shift Independence Law (`Test 99`)

> **Epistemic Status:** **Four substantial permanent-theory theorems proved & verified while sealing BOTH the direct `Conjecture B → ε(B) = o(1/B)` route (`c_B / \ln 3 < 0.1588`), uniform tilted cell counting (`< 0.10`), finite-depth Syracuse-law proofs of `ε(B) = o(1/B)` (single fixed `O(\ln X)`-edit countermodel), AND macroscopic pair-correlation routes (`(6)` proves typical macroscopic shifts obey independent-sampling disagreement `2p(1-p)`, leaving basin masses undetermined) (`Test 99`)** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 99** in [`docs/STATUS.md`](../../docs/STATUS.md).

---

## 1. Direct Fork-Defect Implication & Hard `L^p` Ceiling on `Conjecture B` (`[P][C]`)

1. **Fork Inequality & Clock-Free `Conjecture B` Implication (`(2)–(3)`, `[P]`):**
   - For any nonnegative `v(x) → 0` on odd integers, `Pv(y) = ∑_{Ux = y} v(x)`, and `D(v) = ∑_y (Pv(y) - v(y))_+`, truncation `h = (v - t)_+` gives `t · #{y : ≥ 2 parents have v(x) ≥ t} ≤ D(v)`.
   - Putting `f(x) = ρ_{\lfloor \log_3 x \rfloor}(x)/x`, `v = f 1_{H_B}`, and using Dossier #8's unit floor `w > 0` proves
     $$\varepsilon(B) \;\ll\; Q_B \;\ll\; E(\lfloor \log_3 B \rfloor) \;:=\; \sum_{i \ge \lfloor \log_3 B \rfloor} (i - M + 1) \|\rho_i - \rho_{i-1}\|_1.$$
   - Thus exponential `L^1` mixing `d_i ≤ C e^{-c_B i}` (`Conjecture B`) directly gives **`ε(B) ≪ B^{-c_B / \ln 3}`** with zero clock, zero joint mixing, and zero `1/B` cell-rounding wall (while Wave 100B's literal independent-clock TV substitution hits an `Ω(k^{-1/2})` first-trit dependence floor and cannot produce any power bound).
2. **Exact Moment Obstruction on `c_B` (`(4)`, `[P][C]`):**
   - Combining Rényi-2 criticality `‖ρ_n - ρ_{n-1}‖_2^2 ≫ 1` with the exact `L^p` envelope `r(p)^n ≤ ‖ρ_n‖_p^p ≤ \operatorname{poly}_p(n) r(p)^n` (`r(p) = 3^{p-1}/(2^p - 1)`, `p > 2`) and `L^1`/`L^p` interpolation (`1 ≪_p d_n^{p-2} \operatorname{poly}_p(n) r(p)^n`) and letting `p ↓ 2` proves unconditionally:
     $$c_B \;\le\; \ln 3 - \frac{4}{3} \ln 2 \;\in\; (0.174416047, 0.174416048) \quad\Longrightarrow\quad \frac{c_B}{\ln 3} \;<\; 0.158760330.$$
   - Even at the fastest `c_B` permitted by `L^p` moments (and at Wave 91's `c_B ≈ 0.0394`, giving `0.03586`), this direct implication cannot reach `0.16`, let alone `o(1/B)`.

---

## 2. Sparse-Edit `B^{-g}` Transfer, Tilted-Cell Ceiling, & Single Fixed `O(\ln X)`-Edit Countermodel (`[P][C][R]`)

1. **Sparse-Edit Stage-to-Uniform-Power Transfer (`(5)`, `[P][R]`):**
   - For ANY odd mark set `D` with `#(D ∩ [1, X]) ≤ C (1 + \ln X)^r`, if slow rank-`j` starts (failing to drop below `2^j` within `⌊C_0 j⌋` steps) number `≪ (1 + j)^b 2^{(1 - β) j}`, then Tao Prop. 1.14 + Fork Inequality `(2)` prove **`\sup_{X ≥ B} #(E_B^D ∩ [X, 2X))/X ≪_{α, C, r} B^{-α}`** for every `α < β`.
   - At `C_0 = 1`, elementary parity bijection proves `β = δ_0 ≈ 0.050044` (sharp for `C_0 = 1`, holds for `3n - 1` too).
   - At `C_0 = 15/14`, a self-contained 12-copy quantized chunk collision + **Schlickewei's `p`-adic Subspace Theorem** yields **`β = δ_0 + (0.99 - θ)/14 > g = δ_0 + 1/351 ≈ 0.05289347`**, giving `O(B^{-g})` even under arbitrary `O((\ln X)^r)` edits!
2. **Ceiling on Uniform Tilted Cell Counting (`[P][C]`):**
   - Dropping the exact total `S` and using a uniform cell bound `2^{-d p + o(k)}` hits the `-1` all-ones word obstruction, capping the certifiable exponent at `δ_0 / (1 - u) < 0.086168` at critical tilt `a = 1/\log_2 3` and **`< 0.10`** even after optimizing the Bernoulli tilt `b`.
3. **Single Fixed `O(\ln X)`-Edit Countermodel (`[P][C]`):**
   - Placing infinitely many disjoint Wave 100A cycle junctions at doubling peaks (`h = 109, 1009, 3001, 100003, …`, verified lengths `3, 17, 41, 10,281`, peaks `8, 15, 22, 2,513` bits) yields **one single fixed map** (`d ∈ {1, 7, …, 43}`, `O(\ln X)` edits through `X`) with **identical finite-depth limiting Syracuse laws**, **`ε_{\mathrm{edit}}(B) ≪ B^{-g}`**, AND **`\limsup B ε_{\mathrm{edit}}(B) > 0`** (via first landings at each `h`), defeating any proof of `ε(B) = o(1/B)` using finite-depth Syracuse laws alone even for a single fixed rule!

---

## 3. Typical Macroscopic-Shift Independence Theorem & Barrier (`(6)`, `[P][C][R]`)

> **Theorem (Typical Macroscopic-Shift Independence, `[P][R]`):**
> For `3n ± 1` and any finite edit preserving halving, let `F` be the indicator of any fixed union of components (`p := N^{-1} ∑_{n ≤ N} F(n)`). Then for all but `o(N)` macroscopic shifts `1 ≤ h ≤ N`:
> $$\frac{1}{N} \sum_{n \le N} |F(n + h) - F(n)| \;=\; 2p(1 - p) + o(1), \qquad \frac{1}{N} \sum_{n \le N - h} |F(n + h) - F(n)| \;=\; 2p(1 - p)(1 - h/N) + o(1),$$
> and component disagreement obeys `P_N(h) = 1 - ∑_C p_{C, N}^2 + o(1)`.

- **Proof (`[P]`):** Petojević–Tamura (`O(\sqrt{(1 + \ln(2 + |h|))/(t + 1)})` — sharp on average by symmetric random-walk reflection!) + `2^ℤ 3^ℤ`-dilation invariance forces `F_N(x) - p → 0` weak-* and **`\sup_θ |∑_{n=1}^{2N} (F(n) - p) e^{2\pi i n θ}| = o(N)`** (via Fourier Gram-matrix orthogonality on dense dilations `r ∈ 2^ℤ 3^ℤ` near `1`), and Parseval yields `(6)`!
- **Exact `3n - 1` NTT Verification (`N = 10^6`, `[C]`):** Across ALL `900,001` macroscopic shifts `10^5 ≤ h ≤ 10^6`, `P_N(h)` stays tightly inside **`[0.6601, 0.6724]`** (smooth `2^a 3^b` shifts: `[0.6603, 0.6679]`, matching `1 - ∑ p_C^2 = 0.6661` with zero dyadic advantage).
- **Barrier (`Test 99`):** Local `2^ℤ 3^ℤ` + PT inputs force exact independent-sampling disagreement `2p(1 - p)` on every macroscopic band `u N < h < v N`, leaving basin masses `p` completely undetermined (and identically quadratic for `3n - 1` and high finite-cycle edits).
