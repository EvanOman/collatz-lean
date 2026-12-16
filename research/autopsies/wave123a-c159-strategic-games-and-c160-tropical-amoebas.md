# Wave 123A Autopsy: Strategic Collatz Dynamics & Positional Games (`Continent 159`) and Tropical Geometry, Karp Transfer Spectra, & Real Amoebas (`Continent 160`)

**Date:** 2026-12-15  
**Target:** `Collatz.Conjecture` (`Collatz/Statement.lean`, frozen SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`)  
**Scope:** Two completely untouched mathematical continents — **Continent 159** (impartial Collatz games, infinite-board generalized Sprague–Grundy certificates, signed-choice `3n \pm 1` normal/misère play & aperiodicity, compressed-tree Maker–Breaker & Waiter–Client bias thresholds, budgeted `\{1, 7\}` steering thresholds for `v^+` & sustained `v^-`, and 3-bit adversarial mean-payoff discontinuities) and **Continent 160** (valued-field tropicalization of Collatz cycle curves `F_w(u, v)`, exponential divisibility-blind tropical fibers including primitive critical-line `3x+1` necklaces, exact min-plus tropical resultants vs. integer determinants, exact Karp max-plus/min-plus residue spectra after deleting constant loops, Maslov ultradiscretization, and certified solid real amoebas & Ronkin series for seven cycle curves including `p187`).  
**Lean Formalization:** `0 LOC` (Stage-1 manuscript & exact-arithmetic verification; Stage-2 **CERTIFIED WITH ERRATA** in Wave 141 as [`research/theorems/strategic-games-and-tropical-amoebas.md`](../theorems/strategic-games-and-tropical-amoebas.md), `E1–E5` absorbed).

---

## Executive Summary

| Continent / Test | Core Questions | Verdict | Epistemic Status |
| :--- | :--- | :--- | :--- |
| **Continent 159** (`Test 184`) | Generalized Sprague–Grundy values, compressed-tree positional bias, & budgeted `\{1, 7\}` steering thresholds | **Signed-Choice Draw Paradox + Full-Binary Positional Bias + `0` Limsup vs. `\le 1/4` Sustained Steering:** Proves in the signed-choice game (`(3n \pm 1)/2` on odd `n`) that **either** player can force reaching `1` in `O(\log n)` moves, yet optimal normal play **draws from `5`** (`5 \to 7 \to 10 \to 5`, `G(5) = \infty(\{1\})`, `G(7) = G(10) = \infty(\varnothing)`), proves unconditional **aperiodicity** of normal & misère outcomes, and certifies infinite-board generalized Sprague–Grundy values through `N = 3,072` (first finite `2` at `1643`, plus `mix`, `dec`, & `G_{4095}` inverse boards). Proves pruning unary rays & contracting one-child stretches converts ALL FIVE trees (`3x \pm 1, 3x+5, 5x+1, \mathbb{F}_2[z]`) into the **full binary tree** with exact Maker–Breaker bias `b \le m` (Waiter–Client `b \le 1`). Proves for `\{1, 7\}` steering that the **infimal budget for positive `\limsup` growth is `0`** (`\frac{\rho g}{6+\rho} \le v^+(\rho; x_0) \le g`), certifies **uniform sustained exponential escape `v^-(1/4; x_0) > 0`** for ALL odd starts via a finite binary cover (`H = 25`, `12/19` odd fraction, `2,220` internal nodes), proves a sharp **3-bit adversarial jump at `\rho = 1/2`** (`V_3(\rho) = -1` vs. `\log_2(3)/(2-\rho) - 1`), and bounds the robust finite-lookahead threshold inside `[\rho_0, 1/4]` (`H(\rho_0) = (1 - H(\log_3 2))/\log_3 2`). | **`[P]` / `[C]`** |
| **Continent 160** (`Test 185`) | Tropical cycle hypersurfaces, tropical resultants, Karp max-plus/min-plus transfer spectra, & real amoebas / Ronkin functions | **Exponential Divisibility-Blind Tropical Fibers + Exact Deleted-Loop Karp Spectra + Seven Solid Real Amoebas:** Proves exact valuation-corner, dual-subdivision, and algebraic-closure lifting formulas for `F_w(u, v) = d A_w(u, v) + x v^K - x u^S`, then **refutes** tropical divisibility recovery via two exponential fibers: (1) `2^r` `p187` block concatenations sharing **identical tropical hypersurfaces, dual subdivisions, edge weights, and tropical resultants at ALL primes** yet containing **EXACTLY ONE** integral `3x+5` cycle; and (2) for every `m \ge 1`, `2^n` **primitive critical-line `3x+1` necklaces** (`S = \lceil K\log_2 3\rceil`, discrepancy `\le 24`, rational minima `\to \infty`) sharing all tropical data yet splitting `1/2` mod `5` and `1/(2\cdot 5^{m-1}) + O(\cos(\pi/5^{m-1})^{n-1})` mod `5^m`. Proves exact min-plus Sylvester tropical resultants `v_p(q) U, v_p(2) U`, exact Karp min/max cycle means on `2^k` (`1/k, (k-1)/k` after deleting `0, \xi`), `q^k` (`0, (k-1)/k`), and `3`-adic gap graphs (`L-1, L-M`), and **proves ALL SEVEN real cycle amoebas (`m5, m17, p187, q13, q17, f2, f4`) are SOLID with ZERO bounded complement components** (certifying `m17` via `92` complex-disk annulus strips and all `66` candidate interior lattice points of `p187` via a `9`-level integer-certified C winding-number cover with `0` unclosed boxes), plus convergent Laurent Ronkin series & certified natural-log values at `(2, q)`. | **`[P]` / `[C]`** |

---

## 1. Continent 159 (`Test 184`): Strategic Collatz Dynamics & Positional Games

### 1.1 Impartial Collatz Boards & Infinite-Board Generalized Sprague–Grundy `[P][C]`
- **Deterministic & Inverse Depth Boards (`Prop 159.1`):** On a terminating orbit allowing `1, \dots, m` steps, normal nimber is `\tau \bmod (m+1)` and misère `P` occurs at `\tau \equiv 1 \bmod (m+1)`. On depth-`k` inverse trees `\mathcal{T}_1^{(k)}`, every move drops remaining depth by `1`, forcing nimber `(k - j) \bmod 2` identically (branching never creates nimber `2`).
- **Exact Infinite-Board Closure (`Theorem 159.2`):** For any outdegree-`\le 2` loopy board, testing Nim heaps `j \in \{0, 1, 2\}` via simultaneous least closures `(W, L)` classifies every state into `0, 1, 2` or `\infty(E)` (`|E| \le 1`), with direct-sum soundness proved by lexicographic rank descent. Lower/upper exterior boundary closures bracket finite interiors so matching closures **certify exact infinite-board values including draws**!
- **Signed-Choice Game Paradox & Aperiodicity (`Theorem 159.3`):** Allowing `(3n+1)/2` or `(3n-1)/2` on odd `n`:
  - Either designated player can force hitting `1` in `O(\log n)` moves by choosing the even successor `2a = 2\lfloor(3n+1)/4\rfloor \le (3n+2)/2`.
  - Yet under optimal normal play, `5 \to 7 \to 10 \to 5` is a **DRAW** (`G(5) = \infty(\{1\})`, `G(7) = G(10) = \infty(\varnothing)`) because every exit leads to a winning position for the opponent!
  - Proves exact descent `n \leftrightarrow a` whenever `a` is odd, and proves **unconditional aperiodicity** of both normal and misère outcome sequences (doubling swaps `N \leftrightarrow P` and fixes `D`; any minimal odd period `h` forces `3 \nmid h` and translation invariance by `2`, making all classes `P`, contradiction).
  - Certifies infinite-board values through `N = 3,072` (`B = 40,000`, certified prefix per Stage-2 `E1`: `410` zeros, `390` ones, `2` twos — first finite `2` at `1643` — and `2,270` infinite-valued positions splitting into `2,103` normal-play draws and `167` first-player wins `\infty(\{0\})` per `E5a`; `0` misère draws on `[1, 3072]`), plus `mix` (`(5n+1)/2`), `dec` (`n-1`), and reversed height truncations `G_{4095}` across all five maps.

### 1.2 Positional Thresholds on Productive-Fork Trees (`Theorem 159.4`) `[P]`
- Pruning terminal unary rays (`q \mid x` for integers, `f(1) = 0` for carry-free) and suppressing every one-child stretch reduces ALL FIVE first-hit inverse trees (`3x+1, 3x-1, 3x+5, 5x+1`, carry-free `b = 1`) to the **exact full binary tree**.
- Proves exact Maker–Breaker ray threshold **`b \le m`** (charging all Breaker edges in still-accessible subtrees against the `2 + t` free boundary; for `b > m`, Breaker seals at a uniform finite depth) and exact Waiter–Client threshold **`b \le 1`**. Contrasts with the uncompressed tree where Breaker wins at `m = b = 1` on the initial unary stem `1 \to 2`.

### 1.3 Budgeted `\{1, 7\}` Steering & 3-Bit Adversarial Discontinuity `[P][C]`
- **Unrestricted & Alternating Extremizers (`Theorem 159.5`):** Unrestricted `\{1, 7\}` and `\{1, 3, 5, 7\}` have exact growth rate `g = \log_2(3/2)` from every start (and `\Omega(\log t)` edit runs on the all-odd ray, which is proved non-eventually-periodic); alternating calendar zero-sum play with `\{-1, +1\}` has exact value `0`.
- **Zero Limsup Threshold (`Theorem 159.6`):** For EVERY `0 < \rho \le 1` and EVERY start `x_0` (even under a strict prefix budget `E_t \le \rho K_t`),
  $$\frac{\rho g}{6 + \rho} \le v^+(\rho; x_0) \le g,$$
  proving the infimal budget for positive `\limsup` growth is **exact `0`** (via prepaid free laps `1 \to 2 \to 1` funding arbitrarily tall all-odd spikes).
- **Uniform Sustained Exponential Escape at Budget `1/4` (`Theorem 159.7`):** Exact binary-lift tree covers certify finite-memory bounded-lookahead policies achieving `v^-(1/b; x_0) \ge p\log_2 3 - 1 > 0` from EVERY odd start (and from every start under strict prefix budgets after return-and-reserve):
  - `b = 2` (`H = 7`, `p = 3/4`, `8` internal nodes),
  - `b = 3` (`H = 18`, `p = 2/3`, `159` internal nodes),
  - `b = 4` (`H = 25`, `p = 12/19` since `3^{12} > 2^{19}`, `2,220` internal nodes, `0` unresolved).
- **3-Bit Discontinuity (`Theorem 159.8`) & Entropy Floor (`Prop 159.9`):** On `\mathbb{Z}/8\mathbb{Z}` with Min choosing the next high bit, state `5` has exact value `V_3(\rho) = -1` for `0 \le \rho < 1/2`, jumping discontinuously to `\log_2(3)/(2 - \rho) - 1` for `1/2 \le \rho \le 1`. Against adversarial completions at any finite lookahead, binary-entropy counting pins the robust positive-score threshold inside `[\rho_0, 1/4]` where `H(\rho_0) = (1 - H(\log_3 2))/\log_3 2`.

---

## 2. Continent 160 (`Test 185`): Tropical Geometry, Karp Spectra, & Real Amoebas

### 2.1 Tropical Cycle Curves & Exponential Divisibility-Blind Fibers `[P][C]`
- **Exact Tropical Curve & Lifting (`Prop 160.1`, `Theorem 160.2`):** For `F_w(u, v) = d A_w(u, v) + x v^K - x u^S`, proves exact valuation-corner, dual lower-subdivision, edge multiplicity (`\gcd(|\Delta m_1|, |\Delta m_2|)`), and algebraic-closure lifting formulas over every `\mathbb{Q}_p`. Even the impossible critical-line `3x+1` words `f2, f4` (`S = 5, K = 3`) pass every valuation corner at `(2, 3)` with trial `x = 1`; the arithmetic obstruction lives strictly in residue cancellation at `p \mid D`.
- **Two Exponential Divisibility-Blind Tropical Fibers (`Theorems 160.3 & 160.3a`):**
  - **`3x+5` `p187` Binary Family:** Concatenating `r` copies of block `B` and `B'` (shifting `i_{12}: 14 \to 15` inside the convex hull!) produces `2^r` words with **identical tropical hypersurfaces, dual subdivisions, edge weights, and tropical resultants at ALL primes**, yet **EXACTLY ONE** is an integral `3x+5` cycle (increment `0 < \Delta < 4` cannot be divisible by `2^{14} 3^5`).
  - **Primitive Critical-Line `3x+1` Family (`Theorem 160.3a`):** For every `m \ge 1`, constructs arbitrarily large `K = 12n` with `S = \lceil K\log_2 3\rceil` and `5^m \mid D` hosting `2^n` **primitive necklaces** with discrepancy `\le 24`, rational cycle minima `\to \infty`, and **identical tropical hypersurfaces & resultants at every prime**, yet splitting exactly `1/2` mod `5` and `1/(2\cdot 5^{m-1}) + O(\cos(\pi/5^{m-1})^{n-1})` mod `5^m` (verified up to `K = 33,144, S = 52,532` for `m = 1` and `K = 30,600, S = 48,500` for `m = 3` per Stage-2 `E5c`).
- **Tropical Resultants vs. Determinants (`Theorem 160.4`):** Proves the min-plus Sylvester permanent tropical resultants of `(R, z^S - q^K)` and `(P, t^K - 2^S)` equal `v_p(q) U` and `v_p(2) U` (`U = \min_j\{K i_j + S(K-j)\}`), while exact fraction-free integer determinants show excess on both genuine and impossible words (`v_2 A = 2 > 0` on `m5` and `p187`, `v_q B = 2 > 0` on `q13`, `v_3 B = 2 > 0` on `f2, f4` per Stage-2 `E3, E5d`).

### 2.2 Exact Karp Max-Plus/Min-Plus Spectra & Ultradiscretization `[P][C]`
- **Potential-Game Duality (`Theorem 160.5`):** Proves exact Karp cycle-mean duality `\lambda = \min_\phi \max_{u \to v}(w_{uv} + \phi(v) - \phi(u))`, complete tropical eigenspace characterization via tight paths to critical circuits, and exact equivalence with single-player full-edge deterministic mean-payoff games.
- **Exact Residue Spectra (`Theorem 160.6`):** Computes closed-form min/max odd fractions across all residue graphs (Bellman-certified through `2^9`, `3^6`, and `3^4` gap graphs):
  - Full `2^k`: `0, 1` (loops `0, \xi`); **deleting BOTH constants (`k \ge 2`)**: exact **`1/k` and `(k-1)/k`** with unique cyclic critical circuits `(0 1^{k-1})^\infty` and `(1 0^{k-1})^\infty`!
  - Full `3^k`: `0, 1`; **deleting `0` and `\xi` on `q^k` (`k \ge 2`)**: exact **`0` and `(k-1)/k`** (unique upper circuit `O^{k-1} E`).
  - Exact `q`-adic gap graph (`1 \le a \le M`): `L - 1, L - M` on matching prime `q^k`; `L - 2, L - 2\lfloor M/2\rfloor` for `5x+1` on ternary units (`M \ge 2`).
- **Maslov Ultradiscretization (`Theorem 160.7`):** Proves `\lim_{\epsilon \downarrow 0} \epsilon\ln M_n(s/\epsilon) = n\max\{-s, s(L-1)\}` (support function of `[-1, L-1]`, losing the binomial entropy term) and `s(L-1)` (`s \ge 0`) / `+\infty` (`s < 0`) for Syracuse gaps.

### 2.3 Seven Solid Real Amoebas & Certified Ronkin Series `[P][C]`
- **Theorem 160.8 (Seven Solid Amoebas):** Proves that ALL SEVEN bivariate cycle polynomials (`m5, m17, p187, q13, q17, f2, f4`) have **ZERO bounded complement components** — their complement components correspond bijectively to their Newton-polygon vertices (`4, 5, 7, 4, 5, 4, 5` components), giving exact explicit piecewise-linear spines `\mathcal{S}`:
  - `m5, q13, q17, f2, f4`: elementary real-sign & diagonal dominance proofs (all positive `x` for `f2, f4`);
  - `m17`: reduces to `A + Bt + Ct^5` having `1` or `3` inner roots, eliminates `3` analytically, and certifies `A^4 C/B^5 < -256/3125` across the entire annulus `[1.30, 1.64]` via `92` gap-free exact integer complex-disk strips (`90` touching joins + `2` overlaps, `516` boxes per Stage-2 `E5e`);
  - `p187` (`66` candidate interior lattice points): covers all `7` vertex cones by dyadic squares in exact 64-bit integer interval arithmetic with certified face-dominance and `4`-direction winding-number exclusions, closing **100% of boxes by depth `9`** (`12,544` total discarded boxes, `8,180` depth-`9` leaves, `0` split/unclosed at depth `9` per Stage-2 `E5b`)!
- **Theorem 160.9 (Convergent Ronkin Series):** Proves exact Laurent series `N_F(\ln r, \ln s) = \ln A - \frac12\sum_{j \ge 1} \mathrm{CT}(h^j)/j` (valid on and off the amoeba) with explicit quantitative remainder bound, plus certified 6-digit natural-log Ronkin enclosures at `(2, q)` across all seven curves.

---

## 3. Gate-0, `Theorem M`, & Verification Summary

- **Gate-0 Kills:** Both proposed global engines (`G`: uniform residue potential, `V`: simultaneous tropical obstruction) fail cleanly at Gate 0 — even deleting both constant loops leaves positive Karp mean `(k-1)/k \log_2 3 - 1 > 0` for all `k \ge 3`, and `2^r` / `2^n` fibers share identical tropical curves & resultants while failing `D \mid dQ`. Audited row-by-row across all `16` `Theorem M` classes (`F0–F12`, `F-REC`, `F-LOC`) and all five controls.
- **Bounded Deterministic Replay (`ulimit -v 240000`, `timeout 12s`):** Exited `0`:
  - `PASS frozen Statement.lean`, `PASS SHA-256 manifest 38 files`, `PASS 27 recomputed outputs and all 14 manuscript tables`, `PASS Wave 123A`.
- **Queued for Stage-2 Cross-Model Hostile Refereeing:** Candidate Dossier #45 (highest-priority checks: signed-choice infinite-board Sprague–Grundy closures, `1/4` sustained-escape binary cover, `Theorem 160.3a` primitive critical-line tropical fibers, `m17` annulus disk certification, and `p187` 66-point solid-amoeba C verifier).
