# Wave 125B Autopsy: Permuton Limits & Positive-Braid Knot/Link Invariants of `F_t` (`Continent 167`) and Free Probability, Lifshitz Spectral Tails, & Connes Incidence Metrics (`Continent 168`)

**Date:** 2026-12-15  
**Target:** `Collatz.Conjecture` (`Collatz/Statement.lean`, frozen SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`)  
**Scope:** Two completely untouched mathematical continents — **Continent 167** (quantitative Lebesgue permuton limits of `F_t` and `F_t^{-1}` across all five maps, universal `1/k!` pattern densities and `\mathrm{LIS}/\mathrm{LDS}` bounds, exact positive permutation-braid link invariants including split factors, total canonical genus `g/N^2 \to 1/8`, HOMFLY/Conway/Alexander skein degrees, exact cycle-tower linking mass limit `(1 - \theta)/8`, and sparse-perturbation invariance) and **Continent 168** (Benjamini–Schramm convergence of `S_p` to the Cayley graph of `G_{2, q}`, Voiculescu free cumulants and exact order-`10` / order-`12` failure of asymptotic freeness, exact stretched-exponential Lifshitz spectral edge exponent `1/2`, first-hit inverse-tree spectral moments/cumulants, and exact vertex-constrained electrical minimax formulas for the Connes incidence commutator metric `d_D`).  
**Lean Formalization:** `0 LOC` (Stage-1 manuscript & exact-arithmetic verification; Stage-2 cross-model refereeing queued as Candidate Dossier #49).

---

## Executive Summary

| Continent / Test | Core Questions | Verdict | Epistemic Status |
| :--- | :--- | :--- | :--- |
| **Continent 167** (`Test 192`) | Permuton limits of `F_t, F_t^{-1}`, pattern/LIS statistics, positive-braid link genus & HOMFLY/Alexander degrees, & cycle linking | **Universal Quantitative Lebesgue Permuton + `4^t/8` Link Genus + Exact Skein Degrees & `(1-\theta)/8` Linking Law:** Proves **ALL TEN parity plots** (`F_t` and `F_t^{-1}` across `3+, 3-, 3d5, 5+, \mathrm{CF}`) converge weakly to **uniform area measure `\mathrm{Leb}_{[0, 1]^2}`** with explicit rectangle-discrepancy rates `(1+\log t)t^{-1/4}` (integers, via `2`-adic multiplicative-order cancellation) and `(1+\log t)^{1+\gamma} t^{-\gamma/2}` (`\gamma = \log_2(4/3)`, carry-free, via triangular Frobenius Walsh cancellation!), implying `|t_\sigma - 1/k!| \le k^2 D_t + \binom{k}{2}/N` for every fixed pattern `\sigma \in S_k` and `\max(\mathrm{LIS}, \mathrm{LDS}) \ll N\sqrt{D_t}`. Proves exact positive-braid link invariants (`\chi = N - I`, `2g = I - N + 2s - c`, Bennequin `B = I - N`, total genus `g/N^2 = 1/8 + O(D_t + 1/N)`), exact split cuts (`1, N-2, N-1, N` for `3+` at `t \ge 3`; `1, N` for `3-, 5+, \mathrm{CF}` at `t \ge 2` & `3d5` at `t \ge 4` — never a knot!), exact HOMFLY/Alexander degrees (`\min\deg_v P = \max\deg_z P = H = I - N + 1`, `[z^H] P = v^H(1-v^2)^{s-1}`), exact cycle-tower linking limit `N^{-2}\sum_{C<D} L(C,D) \to (1 - \theta)/8` (`t = 1..14` certified + full binary linking matrices), and `O((t+1)(\sqrt 3/2)^t)` invariance under `O(1+\log X)` sparse edits. | **`[P]` / `[C]` / `[R: Stallings, Seifert]`** |
| **Continent 168** (`Test 193`) | Limiting ESD of `A_p`, Voiculescu free cumulants, Lifshitz spectral tail exponent, & Connes commutator distance `d_D` | **Exact Order-10/12 Freeness Failure + Exact Lifshitz Exponent `1/2` + Vertex-Constrained Electrical Connes Distance Formula:** Proves Benjamini–Schramm convergence `S_p \to \mathrm{Cay}(G_{2, q})` (`O_{R,q,d}(1/p)` bad balls) and weak ESD convergence `\mu_{A_p} \Rightarrow \mu_{G_{2, q}}`; proves exact arcsine free cumulants `\kappa_{2l} = 2(-1)^{l-1} \frac{1}{l}\binom{2l-2}{l-1}` and **exact first nonzero mixed free cumulants at order `10` for `q = 3`** (total **`+20`**, flipping to **`-120`** at order `12`!) and **order `12` for all odd `q \ge 5`** (`+48` for `q = 5, 7`, `+24` for all odd `q \ge 9`; `598`-class census + `436` finite-prime `(p, q)` rows + depth-`7` inverse-tree moments/cumulants). Proves self-containedly **exact Lifshitz spectral edge tail `e^{-C_q/\sqrt\varepsilon} \le \mu([4-\varepsilon, 4]) \le e^{-c_q/\sqrt\varepsilon}`** (exponent `1/2`, distinct from Kesten–McKay `\varepsilon^{3/2}` and `\mathbb{Z}^2` `\varepsilon/(4\pi)`). For the genuine Connes incidence commutator metric `d_D`, proves sharp graph sandwich `L/\sqrt{\Delta} \le d_D(x,y) \le P_L = \sqrt{\lceil L/2\rceil^2 + \lfloor L/2\rfloor^2}` (attained **EXACTLY on every tree**: side branches cost zero!), solves all cycles, and proves an **exact finite electrical minimax determinant formula** `d_D(x,y)^2 = [\max_\lambda \det Q_{\{x\}}(\lambda)/\det Q_{\{x,y\}}(\lambda)]^{-1}` (`d_D(2, 3) = 2/\sqrt 5` for all `N \ge 4` in `G_N^+`). | **`[P]` / `[C]`** |

---

## 1. Continent 167 (`Test 192`): Permuton Limits & Positive-Braid Knot/Link Invariants of `F_t`

### 1.1 Universal Quantitative Lebesgue Permuton & Pattern Convergence (`Theorems 167.1–167.2`) `[P][C]`
- **Quantitative Area Limit (`Theorem 167.1`):** Proves that for BOTH directions `F_t` and `F_t^{-1}` across ALL FIVE maps (`3+, 3-, 3d5, 5+, \mathrm{CF}`), the empirical permuton converges weakly to uniform Lebesgue area measure on `[0, 1]^2` with explicit rectangle discrepancy
  $$D_t \ll \begin{cases} (1+\log t)\, t^{-1/4} & \text{all four integer maps}, \\ (1+\log t)^{1+\gamma}\, t^{-\gamma/2} & \text{carry-free } (\gamma = \log_2(4/3)), \end{cases}$$
  holding even conditionally on any fixed low-bit cylinder! The integer proof exploits multiplicative order `M/4` of `q \in \{3, 5\}` mod `2^m` via binomial residue smoothing; the carry-free proof constructs disjoint parity pairs at `i = \ell - 2^j` producing a triangular system in the binary digits of `K` via `(1+z)^{2^l} = 1 + z^{2^l}`!
- **Patterns, Monotone Runs, & Sign Symmetry (`Theorem 167.2`):** Proves `|t_\sigma - 1/k!| \le k^2 D_t + \binom{k}{2}/N` for every fixed pattern `\sigma \in S_k` (giving inversion & excedance densities `\to 1/2`), `\max(\mathrm{LIS}, \mathrm{LDS}) \ll N\sqrt{D_t}`, and exact `3+` vs. `3-` identities (`\mathrm{inv}^+ + \mathrm{inv}^- = \binom{N-1}{2}`, `\mathrm{des}^+ + \mathrm{des}^- = N - 2`, `\mathrm{LIS}^- = 1 + \mathrm{LDS}^+`). Certified exhaustively through `t = 14` (`N = 16,384`) for all `5` maps (including exact `6` triple-pattern counts and maximal aligned dyadic-box discrepancies).

### 1.2 Positive Permutation-Braid Links, Skein Degrees, & Linking Limit (`Theorems 167.3–167.6`, `Prop 167.4`) `[P][C][R]`
- **Exact Canonical Link Invariants (`Theorem 167.3`, `Prop 167.4`):** For the unique reduced positive permutation braid `\beta^+(\pi)` of length `I = \mathrm{inv}(\pi)` with `c` cycles and `s` split cuts (`\pi[0, j) = [0, j)`), proves `\chi = N - I`, total genus `2g = I - N + 2s - c` (`g/N^2 = 1/8 + O(D_t + 1/N)`), and Bennequin number `B = I - N` (proved maximal among all braid representatives!). Classifies ALL split cuts for every `t`: `1, N-2, N-1, N` for `3+` (`t \ge 3`), `1, N` for `3-, 5+, \mathrm{CF}` (`t \ge 2`) and `3d5` (`t \ge 4`) — so `\widehat{\beta^+(F_t)}` is **never a knot** at any `t \ge 1`.
- **Exact Positive Skein Computation (`§167.4`):** Proves directly by positive-braid word reduction (with no fibering assumption) that the HOMFLY-PT polynomial satisfies `\min\deg_v P = \max\deg_z P = H = I - N + 1`, `\min\deg_z P = 1 - c`, `[z^H] P = v^H (1 - v^2)^{s-1}`, and exact connected-block Alexander breadth `I_{\mathrm{block}} - N_{\mathrm{block}} + 1` (minimizing canonical Seifert genus).
- **Exact Linking-Mass Limit (`Theorem 167.5`) & Sparse Invariance (`Theorem 167.6`):** With `\theta_t = \sum_C (|C|/N)^2 \downarrow \theta`, proves `\lim_{t\to\infty} N^{-2}\sum_{C<D} L(C, D) = (1 - \theta)/8` and `\alpha\beta/4` for any two compatible cycle towers (`t = 1..14` full linking matrices stored & checked in `links.bin`). Proves any `O(1 + \log X)` sparse edit alters only `O((t+1)(\sqrt 3/2)^t)` of `t`-bit strings, preserving the exact permuton limit and discrepancy rate.

---

## 2. Continent 168 (`Test 193`): Free Probability, Lifshitz Tails, & Connes Incidence Metrics

### 2.1 Benjamini–Schramm Limit & Exact Order-10/12 Freeness Failure (`Theorems 168.1, 168.3`, `Prop 168.2`) `[P][C]`
- Proves rooted `R`-balls of the `4`-regular Schreier multigraph `S_p` agree with `G_{2, q} = d\mathbb{Z}[1/(2q)] \rtimes \langle 2, q \rangle` off `O_{R,q,d}(1/p)` vertices, giving weak ESD convergence `\mu_{A_p} \Rightarrow \mu_{G_{2, q}}`.
- Computes exact arcsine free cumulants `\kappa_{2l} = 2(-1)^{l-1} \frac{1}{l}\binom{2l-2}{l-1}` (with Kesten–McKay `4`-regular tree having twice these cumulants and zero mixed blocks) and proves via exhaustive `598`-class cyclically-reduced word enumeration through length `12` that **asymptotic freeness of `(U_a + U_a^*, U_b + U_b^*)` fails precisely at order `10` for `q = 3` and order `12` for every odd `q \ge 5`**:
  - `q = 3`: mixed free cumulant total **`+20`** at order `10` (from `AAbaBABaab`), flipping sign to **`-120`** at order `12` (`m_{12} - m_{12}^{\mathrm{KM}} = 840` minus `960` from order-10/2 noncrossing partitions!);
  - `q = 5, 7`: `0` at order `10`, **`+48`** at order `12`;
  - All odd `q \ge 9`: `0` at order `10`, **`+24`** at order `12` (from universal `ABAbaBabABab`).
- Certifies exact moments & free cumulants for all `436` finite pairs `(p, q \bmod p)` (`p \in \{101, 139, 199\}`) and depth-`7` first-hit inverse trees through `2n = 14` across all `5` maps + binary/ternary/KM trees.

### 2.2 Exact Lifshitz Spectral Edge Exponent `1/2` (`Theorem 168.4`) `[P]`
- Gives a completely self-contained proof (eigenfunction lower bound on `[-m, m]^2` + Hilbert-space spectral-projection upper bound using free-monoid `2^l` ball growth + two-sided Tauberian inversion) that for every fixed odd `q \ge 3` and `d \ne 0`,
  $$e^{-C_q/\sqrt{\varepsilon}} \le \mu_{G_{2, q}}\bigl([4 - \varepsilon, 4]\bigr) = \mu_{G_{2, q}}\bigl([-4, -4 + \varepsilon]\bigr) \le e^{-c_q/\sqrt{\varepsilon}} \qquad (0 < \varepsilon \le 1),$$
  establishing exact double-logarithmic Lifshitz exponent **`1/2`**, cleanly distinct from Kesten–McKay (`\varepsilon^{3/2}` at `2\sqrt 3`) and `\mathbb{Z}^2` (`\varepsilon/(4\pi)` at `4`).

### 2.3 Exact Connes Incidence Commutator Metric (`Theorems 168.5–168.7`) `[P][C]`
- For the discrete Dirac operator `D = \begin{pmatrix} 0 & d^* \\ d & 0 \end{pmatrix}` on `\ell^2(V) \oplus \ell^2(\vec{E})` (with compact-resolvent realization via diagonal `W`), proves the genuine commutator seminorm `L_D(f) = \sup_v \sqrt{\sum_{w \sim v} |f(w) - f(v)|^2}` satisfies the sharp sandwich
  $$\frac{L}{\sqrt{\Delta}} \le d_D(x, y) \le P_L := \sqrt{\lceil L/2\rceil^2 + \lfloor L/2\rfloor^2} \le L \qquad (L = d_{\mathrm{graph}}(x, y)),$$
  with **exact equality `d_D(x, y) = P_L` on EVERY tree** (including `\mathcal{T}_1`: side branches cost zero, giving `L/\sqrt 2` at even depth and `\sqrt{(L^2+1)/2}` at odd depth!).
- Completely solves simple cycles (`Theorem 168.6`: `L/\sqrt 2` for `L = M`, `2/\sqrt 5` on a triangle, `P_L` otherwise), and proves an **exact finite minimax electrical determinant formula (`Theorem 168.7`)**
  $$d_D(x, y)^2 = \left[\max_{\lambda \ge 0,\ \sum \lambda_v = 1} \frac{\det Q_{\{x\}}(\lambda)}{\det Q_{\{x, y\}}(\lambda)}\right]^{-1}$$
  (conductance `\lambda_u + \lambda_v` per edge copy) with a convergent dyadic-grid rational series `(11)`, proving in particular `d_D(2, 3) = 2/\sqrt 5` for ALL `N \ge 4` in `G_N^+` and exact `d_D` values on `S_p` (`p = 5, 101, 139, 199`).

---

## 3. Gate-0, `Theorem M`, & Verification Summary

- **Gate-0 Kills:** Both global amplification routes fail at Gate 0 — removing `b` rows changes `O(b N)` inversions (invisible to `o(N^2)` limits), `S_p` spectra are invariant under `d`-scaling, and high indegree-preserving slot swaps (`h = (4^r - 1)/3 \leftrightarrow z' = (4h - 1)/3`) + sparse `\{1, 7\}` escape + rational shadow `(10)^j (01)^r (10)^{k-j-r}` seal all `16` `Theorem M` classes (`F0–F12`, `F-REC`, `F-LOC`).
- **Bounded Deterministic Replay (`ulimit -v 240000`, `timeout 12s`):** Exited `0`:
  - `OK` on `Collatz/Statement.lean`, all `16` source hashes, all `13` regenerated output/binary files (including `11.95 MB` `links.bin`), and byte-for-byte manuscript match (`PASS Wave 125B`).
- **Queued for Stage-2 Cross-Model Hostile Refereeing:** Candidate Dossier #49 (highest-priority checks: `Theorem 167.1` integer & carry-free quantitative permuton proofs, `§167.4` positive-braid skein degrees, `Theorem 167.5` linking-mass limit, `Theorem 168.3` order-10/12 mixed free cumulants, `Theorem 168.4` self-contained Lifshitz exponent `1/2`, and `Theorem 168.7` vertex-constrained electrical minimax Connes distance).
