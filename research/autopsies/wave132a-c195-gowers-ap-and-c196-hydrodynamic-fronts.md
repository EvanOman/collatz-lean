# Wave 132A Autopsy: Continent 195 (Higher-Order Fourier Analysis & Gowers Norms) & Continent 196 (Hydrodynamic Scaling Limits, Binary-Carry IPS, & FKPP Branching Fronts)

> **Target:** `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**.
> **Outcome (`Tests 222–223`):** **FAST-KILLED AT GATE 0** as global proof engines for `Collatz.Conjecture` (`0` LOC Lean). **Stage-1 Permanent-Theory Candidate Dossier #64 banked** with full executable verification (`PASS`, `6.09 s`, `54,756 KiB` peak RAM under `ulimit -v 240000 && timeout 12s`).

---

## 1. Gate 0 Kill (Both Proposed Global Engines)

Both proposed global engines fail Gate 0 against the standard control suite (`3+`, `3-`, `3d5`, `5+`, `CF1/CF13/CF31/CF35`, finite two-edit cycles, high swap above `2^{71}`, and `O(1 + \log X)` sparse escape):

- **Higher-Order Fourier / AP Engine (`Continent 195`, `Test 222`, `[P][C]`):**
  - Modifying `r` rows shifts any order-`d` Gowers cube moment by at most `2^{d+1}r/N`, any unit-modulus phase test by at most `2r/N`, and any bounded `\ell`-progression product by at most `2\ell r/N`.
  - Under `O(1 + \log X)` sparse edits up to `X`, at times `t \le k`, at most `O((k+1)(\sqrt 3/2)^k)` of `k`-bit trajectories hit an edited site (exponentially below any fixed defect `\varepsilon`, yet exponentially above the `2^{-k}` atomic budget of a single surviving word).
  - Exponential arithmetic-progression excess in `A_k` holds identically on cycling controls (`3-`, `3d5`, and even positive-drift `5+`), so neither uniformity nor AP excess distinguishes `3+` from cycling/escaping maps.
- **Hydrodynamic / Absorbing-Cloud / Branching-Front Engine (`Continent 196`, `Test 223`, `[P][C]`):**
  - A single surviving cycle or escaping ray carries atomic mass `1/N`, while even at fixed initial height the killed discrete random walk already separates exponentially from the Gaussian Fokker–Planck PDE (`I/G \approx 1.011754 > 1`), and finite/high-swap/sparse edits leave permanent surviving atoms invisible to `O(1)`-scale hydrodynamic approximations.
  - Literal inverse levels `A_k` retain the root cycle (`1`), forcing deterministic leftmost speed `0` (not the resampled BRW front speed `g > 0`), and even removing loops fails to give independent resampling or pointwise coverage behind the front.

---

## 2. Stage-1 Banked Permanent Theory (Candidate Dossier #64)

### Continent 195 — Higher-Order Fourier Analysis, Gowers `U^d` Norms, Inverse-Tree Progressions, & Prime-Field Cubic Sums (`Test 222`, `[P][C][R]`)

1. **All-Order Gowers Uniformity on Both Groups (`Theorem 195.1`, `§195.1`):**
   - For **all five rules** (`3+, 3-, 3d5, 5+, CF1`) and **every fixed order `d \ge 2`**, the depth-`k` flip sign `g_k(x) = (-1)^{T^k(x)\bmod D}` is Gowers uniform on **both** the XOR group `\mathbb{F}_2^k` and the cyclic group `\mathbb{Z}/2^k\mathbb{Z}`:
     $$2^{-k} \le \|g_k\|_{U^d}^{2^d} \ll_d \begin{cases}\ell_{d-2}(k)^{-1/4096} & \text{integer rules},\\ \ell_{d-1}(k)^{-1/2} & \text{CF1},\end{cases}$$
     proved via a two-descendant affine-section TV decoupling lemma `(2)` that decreases cube dimension without assuming commutation of the rule and test additions.
   - Implies vanishing correlation with every degree-`< d` polynomial phase (Boolean ANF & cyclic polynomial phases) and asymptotic `m`-term progression count `(2^{-m}+o(1))2^{2k}` in `B_k` for every fixed `m \ge 3`. Proves cyclic reflection closeness `|V_d(g_k^-) - V_d(g_k^+)| \le 2^{d+1-k}` while certifying exact inequality on both groups (full exact numerators `d=2` to `k=14`, `d=3` to `k=12`, `d=4` to `k=10`).

2. **Subexponential Walsh & Cyclic Resonance for `CF1` (`§195.1b`):**
   - Proves `CF1` cannot have exponential Gowers decay on either group: for every fixed `d \ge 2`,
     $$\|g_k\|_{U^d(\mathbb{F}_2^k)} \gg k^{-7/8}, \qquad \|g_k\|_{U^d(\mathbb{Z}/2^k\mathbb{Z})} \ge \exp(-O(\sqrt k \log k))$$
     (and `\gg k^{-4}` along powers of two), certified via an exact C11 signed-flux certificate (`B < 0`, `55` central-kernel masks through `k = 10`).

3. **Arbitrary Finite Integer Patterns at Full Level Exponent in `A_k` (`Theorem 195.2`, `§195.2`):**
   - Constructs an explicit deterministic multi-row cylinder synchronization algorithm for **every** finite integer pattern `F \subset \mathbb{Z}` in one residue class mod `|d|` (including arbitrary runs of consecutive integers for `3+, 3-, 5+`), proving (with Dossier #19 Thm 19.A):
     $$\#\{x : x + F \subset A_k\} = 2^{Hk + o(k)}, \qquad H = \log_2(1 + 1/q),$$
     even with first arrival at `1` required!
   - Proves for every fixed `\ell \ge 3` that the ordinary increasing `\ell`-AP count `N_\ell(A_k)` satisfies `H \le \liminf k^{-1}\log_2 N_\ell \le \limsup k^{-1}\log_2 N_\ell < 2H` (via block-entropy additive energy `< 3H`, plus a self-contained elementary certificate `U^3 < 2L` proving strict exponential excess over matching-size random sets without importing Dossier #19), and `[1, 2\log_2(1.500165)]` for `CF1`.
   - Exact census through `k = 30` (`28` for `CF1`): at `k = 30`, `3+` has `(|A_{30}|, N_3, N_4) = (8608, 233855, 10032)`, `3-` has `(13026, 763654, 48290)`, `3d5` has `(3373, 8197, 554)`, `5+` has `(285, 4, 0)`, and `CF1` (`k = 28`) has `(258932, 2552958945, 582030208)`.

4. **Exact Prime-Field DFT & Persistent Cubic Norm (`§195.3`):**
   - Derives the complete complex DFT `2S_p(a, b)` of the Legendre-parity map on `\mathbb{F}_p` (refuting exact half-integer magnitudes on resonance lines), gives exact real cyclotomic `U^3` coefficients for all admissible primes `5 \le p \le 31`, and via a projective `O(p^3)` formula + Weil's multiplicative character bound proves the persistent cubic resonance
     $$\|e_p(f)\|_{U^3}^8 = \frac{1}{32} + O(p^{-1/2})$$
     generated by the `8` matched cube faces despite `O(\sqrt p)` generic DFT entries.

---

### Continent 196 — Hydrodynamic Scaling Limits, Binary-Carry IPS, Absorbing Cloud, & FKPP Branching Fronts (`Test 223`, `[P][C][R]`)

1. **Binary-Carry IPS, Fundamental Diagram, & Exact Non-Closure (`§196.1`):**
   - Solves the exact stationary carry-chain law `(w_u)` for `q = 3, 5` with i.i.d. Bernoulli-`p` bits, yielding `\Phi(p) = p + (1-2p)H = 2p - C`, net creation `J = p - C`, and exact carry-density derivatives at fairness **`\Phi'(1/2) = 1/3, 1/5, 0`** for `3, 5, \mathrm{CF1}`.
   - Refutes scalar closure away from fairness (`\Phi_9(1/4) = 6397/16276 \ne \Phi_3(\Phi_3(1/4)) = 48241/108004`) via exact doubling-cycle functional equations for `\Phi_Q(p)`, and derives exact carry-run survival and carry-flip avalanche lengths `\mathbb{E}D = 3r/(1-r)` (`a=1`), `(2r+7r^2)/(1-r^2)` (`a=2`).

2. **Exact Multi-Step Carry Front & Window Relaxation (`§196.2`):**
   - Proves the exact conditional fair-tail front law `L \stackrel{d}{=} \lfloor m\log_2 q + E \rfloor` (`E \sim \mathrm{Exp}(\ln 2)`), `L - M\log_2 q \Rightarrow E - U`, **Random Count Theorem** (window discrepancy `O_{p,\tau}((1+\log n)n^{-\alpha})` with `\alpha = -\frac14\log_2(p^2+b^2)`), and **Uniform Deterministic Count Theorem** (via Yu's `2`-adic linear-form bound: discrepancy `\ll \exp(-c'\log n/\log\log n)` even for pure deterministic multiplication and endogenous biased-input shortcut iterations!).
   - Proves sharp `CF1` random-branch total-variation relaxation `O(n^{-1/2+\epsilon})` (vs. `2^l` vs. `2^l-1` non-convergence for fixed `m`), exact `(3d5)-(3+)` boundary correction `(1-2p)[p^j + (-1)^j p^e b^{j-e}]`, and reproducible `100,000`-start `2^{64}` biased-cloud census.

3. **Absorbing Fokker–Planck PDE vs. Discrete Walk & Diophantine Variance Obstruction (`§196.3`):**
   - Proves the negative-drift discrete survival exponent **`I = \ln 2(1 - H_2(1/\log_2 3)) \in [0.03468818523, 0.03468818524]`** strictly exceeds the Gaussian PDE exponent **`G = v^2/(2D) \in [0.03428520074, 0.03428520075]`** by **`I/G \in [1.01175389038, 1.01175389039]`** (`+1.1754%`, exponential separation even at fixed initial height).
   - Proves `E\tau_b = b/\mu + O(1)` and `\operatorname{Var}\tau_b = Db/\mu^3 + O(\sqrt b/\log b)` with a finite signed Cesàro limit, AND proves a sharp **Diophantine Obstruction**: **a uniform `O(1)` variance error (even restricted to `b = \log_2 N`) implies `\log_2 3` is badly approximable (`\inf_{n\ge 1} n\|n\log_2 3\|_{\mathbb{R}/\mathbb{Z}} > 0`)!**
   - Completes an exact `2^{20}`-start census (`t = 10, 20, 40, 80, 160`, `10^{-11}` outward intervals) comparing empirical `E_t`, continuum and matched-atom PDE `P_t`, rotating shell redistribution `M_t` (cutting `t = 20` 35-bin `L^1` error from `0.1067` to `0.0330`), and killed fair walk `W_t`.

4. **Three Left Edges: FKPP Branching Front vs. Deterministic Inverse Levels (`§196.4`):**
   - Proves the resampled 2-type branching random walk satisfies Mallein's FKPP minimum law **`m_k^{\mathrm{BRW}} = g k + \frac{3}{2\theta_*}\ln k + O_{\mathbb{P}}(1)`** with `12`-digit certified `(p_*, g, 1/g, v_{\mathrm{bulk}}, 3/(2\theta_*))` for `CF1, 3, 5` (`q=3`: `g \approx 0.034615558267`, `1/g \approx 28.888743964887`, `v_{\mathrm{bulk}} \approx 0.603759374819`, `3/(2\theta_*) \approx 0.972699565814`).
   - Contrasts literal `A_k` (leftmost speed **`0`** for all five rules due to retained root cycles), proves deterministic integer bulk speed equals `v_{\mathrm{bulk}}` and first-hit `\limsup k^{-1}\log_2\min A_k^{\mathrm{first}} \le g`, and certifies deterministic `CF1` bulk speed `\in [0.655, 0.676]`.

---

## 3. Audit & Epistemic Summary

- **Verification:** C11 + exact-integer/interval Python replay suite verified byte-for-byte (`PASS`) in `6.09 s` (`54,756 KiB` peak RSS) under `(ulimit -v 240000 && timeout 12s ...)`.
- **Lean Budget:** `0` LOC Lean (strict adherence to [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)).
- **Next Target:** Candidate Dossier #64 queued for cross-model Stage-2 refereeing; both higher-order Fourier and hydrodynamic/FKPP proof engines permanently retired (`Tests 222–223`).
