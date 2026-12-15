# Wave 135A Autopsy: Continent 207 (Harmonic Dirichlet Space, WSF/FSF Phase Transition, Cover Times, & UST Color Bias) & Continent 208 (Games–Chan Linear Complexity, Exact ANF Degree, `2`-Adic FCSR Span, & S-Box DDT)

> **Target:** `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**.
> **Outcome (`Tests 232–233`):** **FAST-KILLED AT GATE 0** as global proof engines for `Collatz.Conjecture` (`0` LOC Lean). **Stage-1 Permanent-Theory Candidate Dossier #69 banked** with full executable verification (`PASS`, `6.08 s`, `44,160 KiB` peak RAM under `ulimit -v 240000 && timeout 12s`).

---

## 1. Gate 0 Kill (Both Proposed Global Engines)

Both proposed global engines fail Gate 0 against the full control suite (`3+`, `3-`, `3d5`, `5+`, `CF1/CF13/CF31/CF35`, two-edit cycles, high swap above `2^{71}`, `O(\log X)` sparse escape from `101`, Test 28b, and the even-edge edit `T(2) = 4`):

- **Spanning-Forest / Harmonic-Dirichlet / Cover-Time Engine (`Continent 207`, `Test 232`, `[P][C]`):**
  - Undirected fusion graphs lose legal forward direction: changing only `T(2) = 4` traps `\{2, 4\}` in a cycle avoiding `1` while leaving every simple undirected fusion graph `G_N^+` **literally identical at every cutoff `N`**!
  - All bounded odd-offset rules (including `3-`, `3d5`, `5+`, two-edit cycles, and `O(\log X)` sparse escapes) share the identical collapsed harmonic space `\mathbf{HD}(G_\infty^+) = \mathbb{R}`, identical `\mathrm{WSF} = \mathrm{FSF}`, and identical `t_{\mathrm{cov}}(G_N^+) = \Theta(N \log N)`. Changing `r` arrows with the path intact shifts expected UST color counts by only `O(r)`, and scaling `x \mapsto dx` preserves both modular colors on `S_p`.
- **Cryptographic Complexity / Differential-Table Engine (`Continent 208`, `Test 233`, `[P][C]`):**
  - `3+`, `3d5`, and `5+` share identical maximal spatial complexity (`L = 2^k`, `\deg_{\mathrm{ANF}} = k` for all `k \ge 2`) despite nontrivial positive cycles on `3d5` (`187`) and `5+` (`13, 17`), and every `k`-bit parity bijection carries a full probability-`1` top-bit differential and boomerang (`\delta(\Phi_k) = \beta(\Phi_k) = 2^k`).
  - Along the time axis, a small register can encode a cycle avoiding `1`, while escaping maps span both extremes: the `O(\log X)` sparse escape from `101` has `L_n = B_n = 1` for all `n \ge 1`, whereas Test 28b obeys `\limsup L_n/n \ge 1/2` and `\limsup B_n/n \ge 1/2`. Moreover, under a logarithmic edit set at most `O(k 3^{k/2})` of `2^k` starts see an edit before depth `k`, and a high swap above `2^{71}` leaves all `4,096` depth-`12` codes untouched.

---

## 2. Stage-1 Banked Permanent Theory (Candidate Dossier #69)

### Continent 207 — Harmonic Dirichlet Space, WSF/FSF Phase Transition, Cover Times, & UST Color Bias (`Test 232`, `[P][C][R]`)

1. **Boundary Trace Isomorphism & Spanning-Forest Phase Transition (`§207.1`, `Theorem 207.1`):**
   - Proves on the base fusion `D_\infty^+` that the harmonic Dirichlet space modulo constants is isomorphic with equivalent energy norms to **`\mathbf{HD}(D_\infty^+)/\mathbb{R} \cong H^{1/2}(\mathbb{R}/\mathbb{Z})/\mathbb{R}`** (infinite-dimensional).
   - Proves on **all five augmented graphs `G_\infty^+`** (`3+, 3-, 3d5, 5+, \mathrm{CF1}`, and arbitrary bounded odd offsets for any fixed odd `q > 1`) that every finite-energy function decomposes as `c + u` with `u \in \ell^2` and `\|u\|_2^2 \le C E(f)`, hence **`\mathbf{HD}(G_\infty^+) = \mathbb{R}`**.
   - Deduces via the wired/free transfer-current projection criterion the sharp **spanning-forest phase transition**:
     $$\mathrm{WSF}(D_\infty^+) \ne \mathrm{FSF}(D_\infty^+) \quad \text{(with infinite total marginal gap)}, \qquad \mathrm{WSF}(G_\infty^+) = \mathrm{FSF}(G_\infty^+).$$

2. **Outer-Octave Resistance Localization & Sharp Cover Times (`§207.2`, `Theorems 207.2–207.3`):**
   - Proves on the outer octave `u, v \in [\lceil N/2 \rceil, N]` of `D_N^+` with `\theta = \operatorname{dist}(\log_2(u/v), \mathbb{Z})` the sharp two-sided law
     $$R(u, v) \asymp 1 + \log(1 + N\theta),$$
     so all but `O(N^{3/2})` pairs have `R(u, v) \asymp \log N`, whereas every augmented graph `G_N^+` has uniform `R_{\max}(G_N^+) = \Theta(1)`.
   - Applies Matthews' method with potential-level partitioning to prove exact cover-time orders uniformly in the starting vertex:
     $$t_{\mathrm{cov}}(D_N^+) = \Theta(N(\log N)^2), \qquad t_{\mathrm{cov}}(G_N^+) = \Theta(N \log N).$$

3. **Sharp Prime Cover Concentration & Strict Limiting UST Color Bias (`§207.3`, `Theorem 207.4`):**
   - Proves sharp concentration of the ordinary random cover time `\mathcal{C}_p` on the modular multigraph `S_p` (`p \nmid 2qd`, uniformly in the start):
     $$\mathbb{E}|\mathcal{C}_p - 4 g_* p \log p| = O_q\bigl(p(1 + \log\log p)^3\bigr) \qquad (\text{half-lazy constant } 8 g_*),$$
     and proves exact limiting color inclusion probabilities `g_s = 2(g_* - G_s)` (`g_A + g_B = 1`) for uniform edges of color `s \in \{A, B\}`.
   - Proves algebraically that **no automorphism of `\Gamma = \langle A, B \rangle` swaps `A` and `B`** (`(ACA^{-1})^2 = C` fails under `A \leftrightarrow B`), and constructs exact radius-`12` finite-energy integer voltage certificates (`354,791` vertices for `q = 3`, `551,883` vertices for `q = 5`) proving **strict limiting UST color bias favoring `B`**:
     $$0.500031 < g_B(q=3) < 0.500035, \qquad 0.500004 < g_B(q=5) < 0.500007.$$
   - Certifies every individual rational edge inclusion probability across all good primes `5 \le p \le 61` (`q = 3, 5`) via exact grounded-Laplacian inversion (`L_0 Z_0 = D I`), plus exact inclusion-exclusion cover times at `p = 5, 7` and `N = 5, 8`.

4. **UST Fusion Shares & Strict Oscillation of All Three `CF1` Colors (`§207.4`):**
   - Proves exact local-word series limits for path/doubling/odd UST shares `(u_P, u_D, u_O)` on `D_N^+` and all integer fusions (`3+` and `3-` share identical limits), and continuous dyadic-phase limits `s \in [1, 2]` on `CF1`.
   - Using `8` exact rational spectral moments (`M_{c,\ell} = N^{-1}\operatorname{tr}(B_c W^\ell)`, `0 \le \ell < 8`) via finite-rectangle trace censuses plus exact Rayleigh edge-restoration bounds (`11/1920` loss allowance), proves **all three `CF1` color fractions (`P, D, O`) fail to have an all-size limit** under both tree-share and per-available-edge normalizations (`P` and `D` strictly higher at phase `3/2` than phase `1`; `O` strictly lower).

---

### Continent 208 — Games–Chan Linear Complexity, Exact ANF Degree, `2`-Adic FCSR Span, & S-Box DDT (`Test 233`, `[P][C][R]`)

1. **Complete All-Depth Spatial Classification (`§208.1`, verified through `k = 22`):**
   - Proves the exact Hamming-weight parity law `W_k \equiv (q+d)/2 + [k \ge 2](q-1)/2 \pmod 2` (`W_k^+ + W_k^- = 2^k - 1`) and the **complete exact classification** of `(W_k \bmod 2, L(S_k), \deg_{\mathrm{ANF}}(f_k))` for every depth `k`:
     - **`3+, 3d5, 5+` (`k \ge 2`):** always odd weight, maximal Games–Chan linear complexity **`L = 2^k`**, maximal ANF degree **`k`**.
     - **`3-` (`k \ge 3`):** always even weight, exact **`L = 2^k - 2`**, exact ANF degree **`k - 1`** (`(0, 3, 1)` at `k = 2`).
     - **`CF1` (`k \ge 2`):** odd weight iff `k = 2`, exact **`L = 3 \cdot 2^{k-2} + 1`**, and exact forward ANF degree **`k - \min\{t \ge 0 : k \le 2^{t+1} + t\}`** via explicit Boolean submask-covering optimal omitted-bit witnesses.

2. **Exact Stopping-Time LFSR/FCSR Formulas & Exponential `CF1` Packing Separation (`§208.2`):**
   - Proves for every positive start reaching `1` (first entry `t` into the `1`-cycle of length `S`, `M = 2^S - 1`, `P = 2^t W_j - M R`):
     $$\Phi = -P/M \text{ (reduced)}, \quad L = t + \ell, \quad B = \max\{S, \operatorname{bitlen}(P)\} = \tau + O(1), \quad \lambda_{\mathrm{hardware}} = 2 + \max\{S, \lfloor \log_2 P \rfloor\},$$
     proving one-tap FCSR hardware optimality.
   - Proves sharp worst-case periodic-word-to-address bit-length separation: **`S \log_2 q + O_{q,d}(1)`** for integer rules vs. **exponential `2^S - 1`** for packed `CF1` addresses (attained on `w = 10^{S-1}` at `S = 2, 3, 4, 6, 7, 15`, reaching `B = 32,767` at `S = 15`).
   - Certifies exact prefix jumps `(L_n, H_n)` through `n = 512` (Berlekamp–Massey + exact `2`-adic Gauss-lattice minimizer) across `1, 27, 101, 2^{73}` and both sparse escapes (`101`-ray `L_n = B_n = 1` vs. Test 28b `\limsup L_n/n, B_n/n \ge 1/2`).

3. **Complete S-Box DDT/Boomerang Census, All-Depth Lifting (`Theorem 208.4`), & `3d5` Vanishing Theorem (`§§208.3–208.5`):**
   - Proves unrestricted `\delta(\Phi_k) = \beta(\Phi_k) = 2^k` in both XOR and modular addition, classifies **all probability-`1` differentials** across all depths and all 5 rules, and proves the exact **quarter-probability additive theorem** for all `k \ge 7` (`e = v_2(q-1)`):
     $$\max_{a\text{ odd},\, b} D_k(a, b) = 2^{k-2} + 2^e,$$
     with exact global threshold cell counts `(n_{1/4}, n_{1/2}) = (25, 5)` for `q = 3` and `(51, 11)` for `q = 5`.
   - Proves **`Theorem 208.4`**, pinning exact all-depth (`k \ge 21`, `N = 2^k`) odd-row (`A_k`) and LSB-row (`U_k`) DDT maxima across all five rules:
     - `3+`: `(N/4, N/4)` XOR, `(N/4 + 2, N/8)` add;
     - `3-`: `(N/4, N/16)` XOR, `(N/4 + 2, N/8)` add;
     - `5+`: `(N/16 + 16, N/4096 + 32)` XOR, `(N/4 + 4, N/2048 + 8)` add;
     - `CF1`: `(N/2, N/2)` XOR, `(N/4 + J_k, N/4 + J_k)` add (`J_k = o(N)` exact);
     - `3d5`: `A_k = N/8` (XOR), `N/4 + 2` (add), and the **Vanishing Theorem**:
       $$M_k(3d5) = \max_b \frac{D_k(1, b)}{2^k} \le \Bigl(\frac34\Bigr)^{\lfloor (k-1)/(L+4) \rfloor} + 4 C \, 2^{-L/2} + 16 k \, 2^{-L} = O\bigl(\exp(-c_0 \sqrt{k})\bigr)$$
       simultaneously in both XOR and modular addition!

---

## 3. Audit & Epistemic Summary

- **Verification:** C11 (`-O3 -Wall -Wextra -Wpedantic -Werror`) + exact-integer/Fraction Python suite verified byte-for-byte across all manifest transcripts (`PASS`) in `6.08 s` (`44,160 KiB` peak RSS) under `(ulimit -v 240000 && timeout 12s ...)`.
- **Lean Budget:** `0` LOC Lean (strict adherence to [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)).
- **Next Target:** Candidate Dossier #69 queued for cross-model Stage-2 refereeing; both spanning-forest/cover-time and cryptographic-complexity/DDT proof engines permanently retired (`Tests 232–233`).
