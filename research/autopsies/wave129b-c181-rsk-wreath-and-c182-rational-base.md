# Wave 129B Autopsy — Continent 181 (Itinerary Permutations, RSK Tableaux, & Tree-Automorphism Subgroups) & Continent 182 (Rational Base-`q/2` Numeration, Ostrowski Gap Spectra, & Rational-Cycle Continued Fractions)

> **Status:** `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**. Both proposed global engines fail Gate 0 (**0 LOC Lean**, fast-kill per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)), while producing substantial permanent-theory results (Candidate Dossier #57, queued for cross-model Stage-2 refereeing).

**Reading key:** `[P]` = paper proof, `[C]` = bounded exact computation, `[R: source]` = imported result, `[H]` = open question or unproved hypothesis.

---

## 1. Gate 0 Kill & Adversarial Control Gauntlet (`Tests 208–209`)

1. **Continent 181 (`Test 208` — Itinerary Permutations `F_t`, RSK Tableaux, & Wreath Subgroups):**
   - **Kill (`[P]`):** The itinerary coding `F_t(x) = \sum_{i<t} 2^i (L^i x \bmod 2)` satisfies `F(Lx) = \lfloor F(x)/2 \rfloor` (a left-shift deleting the low `2`-adic digit), NOT iteration of `F` itself. Because `F_t` is a bijection on `\{0, \dots, 2^t - 1\}` by triangularity, every length-`t` bit string appears once; a single marked positive exceptional row never violates any unmarked shape or group-profile inequality. Moreover, `3+` and the cycling shifted map `3d5` share **identical** permutation signs at every depth `t \ge 1`, and a high swap of `h = (4^{3j+1}-1)/3, z = (4h-1)/3` (`j = 17` gives `h > 2^{71}`) installs `h \to 2h \to h` while leaving `F_t` **literally identical** at every fixed horizon `t` (`0` changed rows through `t = 14`).
2. **Continent 182 (`Test 209` — AFS Rational Base-`q/2` Numeration, Ostrowski Rotation, & Cycle Continued Fractions):**
   - **Kill (`[P]`):** Digit-length changes telescope identically; pure zero-carry odd `append 1` holds verbatim for `5+` (which cycles at `13` and `17`); the Ostrowski rotation `\alpha = \log_2 q` depends only on `q` and ignores `d`; exact AFS length balance `3K/2 \le S \le 2K` permits infinitely many formal counts; and an explicit sparse `O(1+\log X)`-edit escape ray from `101` (`d \in \{1, 7\}`) changes only `25, 309, 762` rows at depths `8, 12, 14` while keeping every step odd and `> 3x/2`. Two bounded edits `d(5)=d(11)=7` create the `5 \to 11 \to 20 \to 10 \to 5` cycle while preserving slope and almost all source costs.

---

## 2. Permanent Theory Banked (Candidate Dossier #57)

### Part I — Continent 181: Permutation Signs, RSK Insertion, & Localized Tree Subgroups

- **All-Depth Permutation Signs & `2`-Adic Valuations (`§181.1`, `[P][C][R: C162]`):**
  - By bit-triangularity, `F_t \in W_t` commutes with the top-bit toggle (`C_2 \wr S_{2^{t-1}}`), with `\operatorname{sgn}(F_t) = (-1)^{c_t} = (-1)^{w_{t-1}}` (`w_k = \sum_{x<2^k} \tilde f_k(x)`). All cycle lengths are powers of `2`, governed by parity-XOR lifting on each parent cycle.
  - Exact all-depth sign table: `3+` and `3d5` are `(+,+,-,-,\dots)`, `3-` is `(+,-,+,+,\dots)` (opposite sign for all `t \ge 2`, via `w_k^+ + w_k^- = 2^k - 1`), `5+` is `(+,-,-,-,\dots)`, and `CF1` is `(+,-,-,+,+,\dots)`.
  - For `3-`, `w_{j+1}^- = 2w_j^- + C_j` (`C_j = \sum_{y<2^j, y\equiv 1-2^j \bmod 3} (-1)^{\tilde f_j^-(y)}`), giving an exact all-index `v_2(w_k^-)` criterion (`O(k 2^{\lceil k/2\rceil})` exact window algorithm computed through `k = 34`).
  - **Sharp characteristic-`2` divisibility law (`§181.1a`, `[P][C]`):** Via `O(k^2)` signed-subset DP and a covering-monomial argument, `v_2(w_k^{\mathrm{CF1}}) \ge \lfloor \log_2(k+1) \rfloor - 1` for all `k \ge 1`, with **exact sharpness** `v_2(w_{2^{m+1}-2}^{\mathrm{CF1}}) = m - 1` (`\forall m \ge 1`), verified through `k = 512`.
- **Type-`B` Length, Rothe Diagrams, & Exact RSK Tail-Transposition Law (`§181.2`, `[P][C][R]`):**
  - Proves exact signed-window type-`B` Coxeter length `\ell_B`, quadrant northwest rank formulas, and Greene–Schensted chain bounds `2G_r(U) \le G_r(F_t) \le 2G_r(U) + \max_j (G_j(V)+G_{r-j}(V))` from the top-bit toggle.
  - **Exact RSK tail-transposition law (`[P][R: Stanley]`):** Removing the fixed `0` yields one-line tails `w_+` and `w_- = \operatorname{rev}(w_+)` (pure reversal, no value complement), so `(P(w_-), Q(w_-)) = (P(w_+)^\top, \operatorname{evac}(Q(w_+))^\top)`. Restoring `0` adds one permanent cell to row `1`, giving `\lambda_+ = E\mu`, `\lambda_- = E(\mu^\top)`, and **`\lambda_-^\top = (\mu, 1)`**: the full shapes `\lambda_+` and `\lambda_-` are **never conjugate for any `t \ge 1`** (differing after transposition by a single box moved from a new final row to row `1`), with equal Durfee squares. Complete partitions, hook-length & Vandermonde-product `f^\lambda` certificates, and permutation/orbit data certified through `t = 13, 14` (at `t = 13`, `(LIS, LDS)` across the 5 maps are `(150,240), (241,149), (138,237), (170,176), (200,325)`).
- **All-Unit-Multiplier Theorem & Localized Subgroup Dimensions (`§181.3`, `[P][C][R: C162]`):**
  - Let `J = \overline{\langle F, T, M \rangle}`, `H = \overline{\langle F, T \rangle}`, `G_u = \overline{\langle F, x \mapsto ux \rangle}` (`u \in \{-1, 5\}`), so the three pairs `(F, F^-), (F, T), (F, F^{3d5})` generate `G_{-1}, H, G_5`.
  - **All odd multipliers lie in `J` (`[P]`):** Induction on the root-stabilizer kernel `K_m` proves `N_m \le K_m` and `M^2, V \in [J, N]` at every depth, so every odd `2`-adic unit multiplier (`5^k, -1`, etc.) lies in `J`, with `j_{m+1} = 1 + j_m + \log_2|K_m|` and `g_t(G_u) \le j_{t-1}`.
  - **Exact Hausdorff dimensions & certified `2^{-14}` bracket (`[P][C]`):** With `\delta = \lim j_t/2^t \in [156/256, 177/256]` (depth-`8` collection bounds), localized normal-subgroup commutator estimates and a multi-shell antichain projection test (certifying `8` odd depth-`4` residues for `G_5`, and `1,792` vertices / `3,209,472` ordered pairs across `3,682` orbits on shells `3 \le k \le 16` around `\{1, -1, 1/3, -1/3\}` with `0` failures for `G_{-1}`) prove:
    - `g_t(H) = \delta 2^t + o(2^t)`,
    - **`g_t(G_5) = \delta 2^{t-1} + o(2^t)`** (exact half-dimension of `H`),
    - **`(1 - 2^{-14})\frac{\delta}{2} \le \liminf \frac{g_t(G_{-1})}{2^t} \le \limsup \frac{g_t(G_{-1})}{2^t} \le \frac{\delta}{2}`** (`[H]` exact existence/equality of the `G_{-1}` limit across the remaining `2^{-15}` residual shell mass remains open).
  - Exact finite collection orders, indices, derived subgroups, and 2-generator abelianization cyclic invariants certified through `N = 256` (`t = 8`).

### Part II — Continent 182: AFS Rational Base-`q/2`, Ostrowski Gaps, Beatty Clocks, & Cycle Continued Fractions

- **AFS Rational Base-`q/2` Dictionary & Minimal 3-State Halving Transducer (`§182.1`, `[P][C]`):**
  - Exact odd-step formula `\mathrm{rep}_{q/2}((qn+d)/2) = \mathrm{rep}_{q/2}(n+u) \cdot r` (`d = qu + r`): pure zero-carry `append 1` for `3+` and `5+`, vs. unbounded prefix updates `(n-1)\cdot 2` (`3-`) and `(n+1)\cdot 2` (`3d5`).
  - **Minimal 3-state synchronous halving transducer (`[P]`):** Reading reversed valid AFS digits of even `n = 2m`, the carry `c_i = n_i - 2m_i \in \{0, 1, 2\}` closes on **3 states** (`b_i \equiv 2^{-1}a_i - c_i \pmod q`, `c_{i+1} = (2c_i + 2b_i - a_i)/q`). Three states are provably **minimal**, yet carry propagation has **unbounded duration** (e.g. `n = q^k - 1`).
  - Exact length drops: `L(n) - L(n/2) \in \{1, 2\}` in base `3/2` (`\in \{0, 1\}` in base `5/2`), forcing exact cycle loss counts `h_1 = 2S - 3K`, `h_2 = 2K - S` (`3K/2 \le S \le 2K`) for `3+` and `h_1 = K, h_0 = S - 2K` for `5+`. Exhaustively verified across `1 \le n \le 10^5` and all canonical control cycles.
- **Ostrowski Numeration, Complete Three-Distance Gap Spectrum, & False `\Omega(\log n)` Disproof (`§182.2–182.3`, `[P][C]`):**
  - Certifies 51 partial quotients and convergents of `\log_2 3` and `\log_2 5` (`10^{150}` integer interval arithmetic) and derives the exact Three-Distance gap multiset `A^{[K-u]}, B^{[s]}, (A+B)^{[u-s]}` for all `K \ge 1`, evaluated at `K \in \{1, 2, 7, 17, 306, 15601, 79335, 190537, 397573379\}` and cross-checked by direct sorting for `K \le 400`.
  - **Disproof of universal `\Omega(\log n)` discrepancy (`§182.3`, `[P]`):** Reproves interval Hecke–Kesten (bounded remainder `\iff \gamma \in \mathbb{Z}\alpha + \mathbb{Z}`), then proves by lacunary convergent-error binary subsums that for **every** irrational rotation and **every** diverging `h(n) \to \infty` (e.g. `\sqrt{\log(2+n)}`), **uncountably many** non-BRS interval lengths satisfy `\sup_x |D_n(I, x)| = O(1 + h(n))`.
- **Beatty Clock Trichotomy (`§182.4`, `[P][C][R: Dossiers #20, #21, Gelfond–Schneider]`):**
  - Let `A = \{\lfloor m \log_2 3 \rfloor\}` (`\beta = \log_3 2`). Under Dossier #21's rotating local limit (`p > 0` via Dossier #7), **shortcut stopping times** `\tau \in A` have cluster interval `[\min W, \max W]` (**NO natural density**, linear-scale discrepancy of both signs; logarithmic density `p\beta`, confirmed directly on shells `[3^j/2, 3^j e^{-16/25})`); **ordinary stopping times** `\tau_C = \tau + O \in A` have exact natural density `p\beta` (discrepancy `o(X)`, since `k/\lambda + m\lambda \in \mathbb{Z}` is impossible by Gelfond–Schneider); and **input Beatty marks** `n \in A` paired with any bounded clock function have uniform discrepancy `O(X/\sqrt{\log X})` via Dossier #20 shift mergers. Verified through `X = 10^5`.
- **Linear Average Continued-Fraction Length for Rational Cycle Starts (`§182.5`, `[P][C]`):**
  - **Theorem (`[P]`, zero randomness hypothesis):** For each `q \in \{3, 5\}`, outside an exponentially small fraction of primitive length-`S` words, the regular continued fraction of the cycle start `Q/D` satisfies **`L_{\mathrm{CF}}(Q/D) > S/16`** (combining prefix-stopped `B^{9/16}` grid-point counting, Hoeffding prefix odd-count concentration, and injectivity of `w \mapsto Q(w)/D` at fixed `(S, K)`). Thus average and maximum CF lengths are both `\Theta_q(S)`, while worst-case digit sum and max quotient are `2^{\Theta_q(S)}`.
  - Exact exhaustive primitive-word census certified for all `1 \le S \le 18` (`523,132` primitive words per multiplier; at `S = 18`, mean lengths are `3051854/261576 \approx 11.667` for `q = 3` and `3555995/261576 \approx 13.595` for `q = 5`, max lengths `25` and `32`).

---

## 3. Reproducibility & Verification Summary

- Verified under `(ulimit -v 240000 && timeout 12s ...)` in **4.92 seconds** with zero repository/Lean modifications: frozen `Collatz/Statement.lean` SHA-256 verified, all `SHA256SUMS` matched, all C11 (`-O3 -Wall -Wextra -pedantic`) and integer Python verifiers rebuilt and recomputed byte-for-byte against stored certificates, including independent evacuation/Rothe checks (`t = 1..9`) and `1,860` small-stratum cross-checks (`S \le 9`).
