# Wave 182A — Continent 393 (Modern Channel Coding: Polar Codes [Arıkan Polarization], LDPC Belief Propagation & Viterbi/BCJR Trellis Decoding) & Continent 394 (Graph Coloring, Chromatic Polynomials, Stanley Acyclic Orientations & Fractional / Vizing Edge Colorings)

- **Scope:** Elimination Filter Tests **420–421** (Published Continents **393–394**; Candidate Dossier **#163**; fast-kill C11 verification, `0` LOC Lean per `docs/METHODOLOGY.md`).
- **Independent Replay Verification:** Both C11 suites compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` (`0` warnings) and independently replayed under `ulimit -v 240000` and `timeout 12s` per binary (`EXIT 0`):
  - **Continent 393 (Test 420 — Modern Channel Coding: Polar, LDPC & Viterbi/BCJR):** 4 binaries, `10.5 s` total, `9` proved theorem blocks (`P1–P9`, including carry-channel unique BEC symmetry iff $d = (q-1)/2$ [`3x+1`, `7x+3`] & universal Hassani–Alishahi–Urbanke polar exponent $\hat{\mu} \in [3.61, 3.70]$, universal $2$-adic channel collapse to $\mathrm{BEC}(1-2^{-(j-1)})$ & $\mathrm{BSC}(1/4)$ [`0.00e+00` err], linearized carry-parity girth dichotomy $g = 6$ for $q \in \{3, 5\}$ vs $g = 4$ [`5x` BP–MAP gap] for $q = 7$, $2$-adic Tanner rank $N/2$ with zero BP–MAP gap, Klein-4 product-trellis collapse to $(q+1)^2/4$ classes & $d_{\mathrm{free}}^{\mathrm{sys}} = 3 \iff w_{\mathrm{NAF}}(q) = 2$, BCJR beating Viterbi by `10–12%`, bitwise `0.00e+00` rotation invariance, `100%` `rank == poly_gcd`), and dead-on real-cycle null (`48.1%–51.4%` percentiles, all `|z| <= 1.2 SE`).
  - **Continent 394 (Test 421 — Graph Coloring, Chromatic Polynomials & Stanley Acyclic Orientations):** 4 binaries, `5.05 s` total, `6` proved theorem blocks (`T1.1–T4.2`, including exact pseudoforest unit-circle root law, universal Lagarias–Bernstein $(q,d)$-invariance of $\Lambda_k(q,d)$ [`a(\Lambda_5) = 63,672,509,520`], modular $d$-invariance & time-reversal $q$-duality $U_p^{(q,1)} \cong U_p^{(4q^{-1}\bmod p, 1)}$, functional-graph square chordality/imperfection dichotomy, exact Vizing Class 2 & zero Alon–Tarsi list-coloring gap [`19/19` $U_p$ certified $\mathrm{ch} = \mathrm{AT} = \chi$], and outerplanarity of $G_{\mathrm{vis}}(\mathbf{v})$ [`100%`, `0/207` Class 2, exact $a(G_{\mathrm{vis}}) = 2\prod_j (2^{f_j-1}-1)$]), `0` mismatches vs Björklund–Husfeldt Zeta / brute force, `100%` Huh log-concavity & Jackson zero-free, strict fractional separations $\omega < \chi_f < \chi$ (`|\chi_f - \omega_f| < 10^{-17}`), `621` rotation checks `<= 3.33e-16`, and complete Stratum B null (`|t| <= 0.74`).
- **Gate-0 Verdict:** **BOTH CONTINENTS CLOSED — STRUCTURALLY COMPLETE, GATE-0 NEGATIVE.** Neither polar scaling exponents, LDPC Tanner girths/stopping sets/BP thresholds, and Viterbi/BCJR convolutional free distances nor chromatic polynomials, Stanley acyclic orientations, chromatic roots, fractional chromatic numbers, and Vizing/Alon–Tarsi colorings separate `3x+1` from cycling `q = 3` controls or obstruct nontrivial `3x+1` cycles.

---

# Part I — Continent 393 (Elimination Filter Test 420): Modern Channel Coding — Polar Codes, LDPC Belief Propagation & Viterbi/BCJR Trellis Decoding

# Wave 182A-A — Continent C393 (Test 420): Modern Channel Coding — Polar Codes (Arıkan Polarization), LDPC Belief Propagation & Viterbi Trellis Decoding

**Status:** Fast-Kill Elimination Test `420` (0 LOC Lean; 4 exact C11 instruments)  
**Epistemic Tags:** `[P]` Proved theorem, `[C]` Exact/replayed C11 computation, `[R]` Refuted hypothesis, `[H]` Heuristic

---

## Executive Summary

We subject the Collatz map $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$ ($q \in \{3, 5, 7, 11\}$, $d \in \{\pm 1, +5, \dots\}$) and the full primitive real-cycle atlas ($3x+d$ for odd $|d| \le 199$, $L \ge 5$, plus $5x+1$ and $7x+1$) to four orthogonal instruments from modern channel coding theory: (1) exact Arıkan polar channel combining/splitting with certified Tal–Vardy degrading/upgrading bounds, (2) exact LDPC Tanner-graph girth, stopping-set spectrum, BEC peeling vs. $\mathbb{F}_2$-RREF MAP thresholds, and Sum-Product LLR Belief Propagation, (3) exact $q$-state ripple-carry convolutional product-trellis free-distance spectra, Viterbi ML, and log-domain BCJR MAP decoding, and (4) rotation-invariant QC-LDPC and tail-biting Viterbi invariants across 212 primitive $3x+d$ real cycles.

Every instrument produces sharp exact algebraic theorems `[P]` — including an **exact finite-$k$ carry-symmetry characterization** (singling out $d = (q-1)/2$, uniquely $d = 1$ for $q = 3$), **universal 2-adic channel collapse** to $\mathrm{BEC}(1-2^{-(j-1)})$ and $\mathrm{BSC}(1/4)$, **exact rank collapse** ($\mathrm{rank}_{\mathbb{F}_2} = 2^{k-2}$) of the 2-adic Syracuse Tanner graph, a **linearized girth dichotomy** ($g = 6$ for Fermat-form $q \in \{3,5\}$ vs. $g = 4$ for $q = 7$), **Klein-4 product-trellis collapse** to $(q+1)^2/4$ classes with NAF-weight free-distance dichotomy ($d_{\mathrm{free}}^{\mathrm{sys}} = 3$ for $q \in \{3,5,7\}$, $4$ for $q = 11$; $d_{\mathrm{free}}^{\mathrm{diff}}(3) = 2$), and **exact emptiness of Stratum A for $d < 0$**. Yet **none of these modern-coding invariants yields a global obstruction to nontrivial $3x+1$ cycles or divergent orbits** `[R]`, because every asymptotic polar, LDPC, and trellis invariant is structurally $d$-blind (identical across $3x+1$, $3x-1$, and $3x+5$), and real cycles sit dead on the matched random-bridge null (`48.1%–51.4%` empirical percentiles across all five metrics).

---

## 1. Arıkan Polar-Code Channel Polarization & Tal–Vardy Bounds

### Exact Algebraic Channel Theorems `[P]`

- **Theorem P1 (Finite-$k$ Carry-Channel Duality & Unique Symmetry `[P]`):** For odd $q \ge 3$, odd $d \in \mathbb{Z}$, and $2^k > |d| + q$, the binary-input carry channel $W_{\mathrm{carry}}^{(q,d)}(k): x_k \mapsto c_{k+1} = \lfloor (q(x_{\mathrm{lo}} + 2^k x_k) + d)/2^{k+1} \rfloor$ ($x_{\mathrm{lo}} \sim \mathrm{Unif}[0, 2^k-1]$) has a single ambiguous output $r^* = (q-1)/2$ with transition counts $N_1(q,d,k) = \lceil (2^k - d)/q \rceil$ and $N_0(q,d,k) = N_1(q, q - 1 - d, k)$ (by the involution $x' = (2^k - 1) - x$). Hence:
  1. $W_{\mathrm{carry}}^{(q,d)}(k)$ is an **exact symmetric BEC for every $k$** if and only if $d = (q-1)/2$ (for $q = 3$: uniquely $d = +1$; for $q = 7$: uniquely $d = +3$; for $q = 5$: no odd $d$, symmetric only at even $k$).
  2. For all $(q, d)$, $W_{\mathrm{carry}}^{(q,d)}(k) \to \mathrm{BEC}(1/q)$ in total variation distance $O(|d| \cdot 2^{-k})$, with exact Bhattacharyya parameter $Z = \sqrt{N_0 N_1}/2^k \to 1/q$ and capacity $I = 1 - \frac{N_0+N_1}{2^{k+1}} h_2(\frac{N_0}{N_0+N_1}) \to 1 - 1/q$.
- **Theorem P2 (Universal 2-adic Syracuse Channel Collapse `[P]`):** On Haar-uniform odd $x \in \mathbb{Z}_2^{\mathrm{odd}}$, independently of ALL odd $(q, d)$:
  1. The valuation channel $W_{\mathrm{val}}^{(q,d,j)}: x_j \mapsto v_2(qx+d)$ ($j \ge 1$) is **exactly** $\mathrm{BEC}(1 - 2^{-(j-1)})$ ($C = 2^{-(j-1)}$, $Z = 1 - 2^{-(j-1)}$, verified to `0.00e+00` max error for $j = 1..4$ across all 5 families `[C]`).
  2. The bit-observation channel $W_{\mathrm{Syr}}^{(q,d)}: x_2 \mapsto T_{q,d}(x) \bmod 2^r$ ($r \ge 2$) is **exactly** $\mathrm{BSC}(1/4)$ ($C = 1 - h_2(1/4) \approx 0.188722$, $Z = \sqrt{3}/2 \approx 0.866025$), because $v_2 = 1$ (prob $1/2$) transmits $x_2$ noiselessly into bit 1 of $T(x)$, while $v_2 \ge 2$ (prob $1/2$) randomizes it uniformly.

### Exact Polarization & Certified Tal–Vardy Tables `[C]`

Exact BEC($1/q$) polarization ($Z^- = 2Z - Z^2$, $Z^+ = Z^2$, transition band $\delta = 10^{-3}$, rate $0.8C$ SC block-error union bound $\sum_{i \in \mathcal{A}} Z_N^{(i)}$):

| Channel ($C$) | $N = 2^8$ Good / Unpol / $\mathrm{SC}_{0.8C}$ | $N = 2^{10}$ Good / Unpol / $\mathrm{SC}_{0.8C}$ | $N = 2^{16}$ Good / Unpol / $\mathrm{SC}_{0.8C}$ | $\hat{\mu}(2^{14}\!\to\!2^{16})$ |
| :--- | :--- | :--- | :--- | :---: |
| $\mathrm{BEC}(1/3)$ ($0.6667$) | `0.4180` / `0.4414` / `3.44e-1` | `0.5020` / `0.3057` / `1.18e-1` | `0.6147` / `0.1002` / `9.96e-11` | `3.698` |
| $\mathrm{BEC}(1/5)$ ($0.8000$) | `0.5742` / `0.3633` / `5.86e-2` | `0.6514` / `0.2510` / `5.95e-3` | `0.7569` / `0.0806` / `5.02e-18` | `3.606` |
| $\mathrm{BEC}(1/7)$ ($0.8571$) | `0.6602` / `0.3008` / `1.68e-2` | `0.7275` / `0.2100` / `7.17e-4` | `0.8201` / `0.0676` / `5.20e-24` | `3.674` |

All three $q \in \{3, 5, 7\}$ converge to the universal Hassani–Alishahi–Urbanke BEC scaling exponent $\mu_{\mathrm{BEC}} \approx 3.627$, while SC error at fixed relative backoff $R = 0.8C$ drops dramatically with $q$ (by $13$ orders of magnitude from $q = 3$ to $q = 7$ at $N = 2^{16}$) solely because the absolute rate gap $0.2C = 0.2(1 - 1/q)$ widens with $q$.

Exact finite-$k$ carry-channel symmetry & TV convergence $W_{\mathrm{carry}}^{(q,d)}(k) \to \mathrm{BEC}(1/q)$ (`[C]`, witnessing Theorem P1):

| Family | $k\!=\!5$: $(N_0, N_1)$ / TV / Sym | $k\!=\!8$: $(N_0, N_1)$ / TV / Sym | $k\!=\!12$: $(N_0, N_1)$ / TV / Sym | Limit $C_\infty$ |
| :--- | :--- | :--- | :--- | :---: |
| `3x+1` | `(11, 11)` / `1.04e-2` / `EXACT_BEC` | `(85, 85)` / `1.30e-3` / `EXACT_BEC` | `(1365, 1365)` / `8.14e-5` / `EXACT_BEC` | `0.6667` |
| `3x-1` | `(10, 11)` / `1.56e-2` / `ASYM` | `(85, 86)` / `1.95e-3` / `ASYM` | `(1365, 1366)` / `1.22e-4` / `ASYM` | `0.6667` |
| `3x+5` | `(12, 9)` / `4.69e-2` / `ASYM` | `(87, 84)` / `5.86e-3` / `ASYM` | `(1367, 1364)` / `3.66e-4` / `ASYM` | `0.6667` |
| `5x+1` | `(6, 7)` / `1.56e-2` / `ASYM` | `(51, 51)` / `7.81e-4` / `EXACT_BEC` | `(819, 819)` / `4.88e-5` / `EXACT_BEC` | `0.8000` |
| `7x+1` | `(4, 5)` / `1.56e-2` / `ASYM` | `(36, 37)` / `1.95e-3` / `ASYM` | `(585, 585)` / `3.49e-5` / `EXACT_BEC` | `0.8571` |
| `7x+3` | `(5, 5)` / `1.34e-2` / `EXACT_BEC` | `(37, 37)` / `1.67e-3` / `EXACT_BEC` | `(585, 585)` / `3.49e-5` / `EXACT_BEC` | `0.8571` |

Exact Tal–Vardy certified degrading/upgrading polar transform ($Q = 16$ bins, $N = 1024$) on actual finite-$k$ carry channels ($k = 5$, exposing $O(2^{-k})$ asymmetry) and genuine non-BEC Syracuse DMCs ($x_2 \mapsto T(x) \bmod 16$ on $2^{11}$ odd inputs):

| Channel | $I(W)$ | $Z(W)$ | $N\!=\!1024$ Good $[\mathrm{deg}, \mathrm{upg}]$ | Unpol $[\mathrm{deg}, \mathrm{upg}]$ | $\mathrm{SC}_{0.8C}$ $[\mathrm{deg}, \mathrm{upg}]$ | $\max \Delta Z$ | $\hat{\mu}(2^8\!\to\!2^{10})$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $W_{\mathrm{carry}}(3x+1, k\!=\!5)$ | `0.6563` | `0.3438` | `0.4893` / `0.4893` | `0.3115` / `0.3115` | `1.34e-1` / `1.34e-1` | `0.00e+0` | `4.082` |
| $W_{\mathrm{carry}}(3x-1, k\!=\!5)$ | `0.6724` | `0.3278` | `0.5059` / `0.5059` | `0.3047` / `0.3047` | `1.03e-1` / `1.03e-1` | `8.25e-5` | `3.653` |
| $W_{\mathrm{carry}}(3x+5, k\!=\!5)$ | `0.6767` | `0.3248` | `0.5088` / `0.5088` | `0.3047` / `0.3047` | `1.04e-1` / `1.03e-1` | `1.39e-3` | `3.740` |
| $W_{\mathrm{carry}}(5x+1, k\!=\!5)$ | `0.7977` | `0.2025` | `0.6494` / `0.6504` | `0.2510` / `0.2500` | `6.50e-3` / `6.50e-3` | `1.96e-4` | `3.749` |
| $W_{\mathrm{carry}}(7x+1, k\!=\!5)$ | `0.8606` | `0.1398` | `0.7305` / `0.7305` | `0.2100` / `0.2100` | `6.55e-4` / `6.52e-4` | `3.47e-4` | `3.723` |
| $W_{\mathrm{Syr}}(3x+1)$ | `0.1880` | `0.8666` | `0.0654` / `0.0674` | `0.2891` / `0.2871` | `7.62e+0` / `6.98e+0` | `2.21e-2` | `4.320` |
| $W_{\mathrm{Syr}}(3x-1)$ | `0.1895` | `0.8655` | `0.0674` / `0.0684` | `0.2891` / `0.2891` | `7.84e+0` / `7.24e+0` | `2.04e-2` | `4.193` |
| $W_{\mathrm{Syr}}(5x+1)$ | `0.1887` | `0.8660` | `0.0664` / `0.0684` | `0.2881` / `0.2871` | `7.73e+0` / `7.12e+0` | `2.19e-2` | `4.150` |
| $W_{\mathrm{Syr}}(7x+1)$ | `0.1880` | `0.8666` | `0.0654` / `0.0674` | `0.2891` / `0.2871` | `7.62e+0` / `7.00e+0` | `2.10e-2` | `4.320` |

**Finding `[R]`:** Finite-$k$ carry asymmetry vanishes exponentially (`TV` $\le 3.7 \times 10^{-4}$ at $k = 12$) and leaves $\mu$ pinned to $\mu_{\mathrm{BEC}} \approx 3.63$, while the non-BEC Syracuse DMC $W_{\mathrm{Syr}}$ sits identically in the universal $\mathrm{BSC}(1/4)$ universality class ($\hat{\mu} \approx 4.2\text{--}4.3$) across all $(q, d)$.

---

## 2. LDPC Tanner Graphs, Girth, Stopping Sets & Belief Propagation

### Exact Structural Theorems `[P]`

- **Theorem P3 (Linearized Carry-Parity Girth Dichotomy `[P]`):** Let $q = \sum_{r \in S_q} 2^r$. The $T$-step ($T \ge 2$) linearized carry-parity Tanner graph $H_{\mathrm{lin}}(q, k, T)$ is **100% independent of $d$** (which enters only the syndrome) and has exact Tanner girth:
  - $g = 6$ ($N_4 = 0$) whenever $|S_q| = 2$ (Fermat-form $q = 2^a + 1$, e.g. $q = 3, 5$), splitting into $\gcd(a, k)$ isomorphic components (2 disjoint even/odd subgraphs for $q = 5$);
  - $g = 4$ whenever $S_q$ has a repeated nonzero difference (e.g. $q = 7$, $S_7 = \{0,1,2\}$, generating $N_4 = T k$ deterministic 4-cycles).
- **Theorem P4 (2-adic Syracuse Tanner Rank Collapse `[P]`):** For EVERY odd $q \ge 3$, odd $d \in \mathbb{Z}$, and $k \ge 3$, the $2^{k-1} \times 2^{k-1}$ 2-adic Syracuse bi-adjacency matrix $B_k(q, d)$ over $\mathbb{F}_2$ has:
  1. Every row with $v_2(qx+d) = r \ge 2$ equal to the $\mathbb{F}_2$-XOR of $2^{r-1}$ disjoint weight-2 rows with $v_2 = 1$, forcing **exact $\mathbb{F}_2$-rank $= 2^{k-2} = N/2$** (rate $R = 1/2$);
  2. Exact girth $g = 4$, exact $s_{\min} = d_{\min} = 2$ (the $2^{k-2}$ disjoint pairs $\{y, y + 2^{k-1}\}$), and **exact zero BP-to-MAP gap**: both iterative peeling and exact $\mathbb{F}_2$-RREF MAP suffer identical bit-erasure rate $\epsilon^2$ (crossing $0.05$ at $\epsilon^* = \sqrt{0.05} \approx 0.2236$).
- **Theorem P5 (Odd-Prime Quotient Tree-Overlap 4-Cycle Law `[P]`):** In the rate-$\frac{1}{2}$ odd-prime Collatz quotient parity-check graph $H_p(q, d) \in \mathbb{F}_2^{\frac{p-1}{2} \times p}$ (row $x \in \{1, \dots, (p-1)/2\}$ checking $\{x, T_0(x), T_1(x), T_0 T_1(x), T_1 T_0(x), T_1^2(x)\} \bmod p$), check rows $x$ and $T_0(x)$ share $\{T_0(x), T_1 T_0(x)\}$ and check rows $x$ and $T_1(x)$ share $\{T_1(x), T_0 T_1(x), T_1^2(x)\}$, producing $N_4(H_p) = \Theta(p) \approx 1.4 p$ algebraic 4-cycles versus $O(1)$ (Poisson mean $25$) for matched random $(3,6)$-regular graphs.

### Exact LDPC & Belief Propagation Table `[C]`

| Parity-Check System | Size ($m\!\times\!n$) | $\mathrm{rk}_{\mathbb{F}_2}$ ($R$) | $(\bar{d}_v, \bar{d}_c)$ | $g$ | $N_4$ | $s_{\min}$ | $\epsilon_{\mathrm{BP}}^*$ | $\epsilon_{\mathrm{MAP}}^*$ | BP–MAP Gap | BSC BP BER ($p\!=\!.02 / .06 / .10$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $H_{\mathrm{lin}}(q\!=\!3, k\!=\!40, T\!=\!2)$ | `80x120` | `80` (`0.333`) | `2.00, 3.00` | `6` | `0` | `<=5` | `0.460` | `0.472` | `0.011` | — |
| $H_{\mathrm{lin}}(q\!=\!5, k\!=\!40, T\!=\!2)$ | `80x120` | `80` (`0.333`) | `2.00, 3.00` | `6` | `0` | `<=5` | `0.459` | `0.470` | `0.011` | — |
| $H_{\mathrm{lin}}(q\!=\!7, k\!=\!40, T\!=\!2)$ | `80x120` | `80` (`0.333`) | `2.67, 4.00` | `4` | `80` | `<=6` | `0.462` | `0.520` | `0.058` | — |
| $B_{k=7}(q,d)$ (all 5 fam.) | `64x64` | `32` (`0.500`) | `7.00, 7.00` | `4` | `7008` | `==2` | `0.221` | `0.221` | `0.000` | — |
| $H_{127}(3x+1)$ | `63x127` | `63` (`0.504`) | `2.94, 5.92` | `4` | `176` | `==1` | `0.357` | `0.401` | `0.044` | `0.0027 / 0.0181 / 0.0701` |
| $H_{127}(3x-1)$ | `63x127` | `63` (`0.504`) | `2.93, 5.90` | `4` | `182` | `==2` | `0.331` | `0.391` | `0.061` | `0.0048 / 0.0197 / 0.0711` |
| $H_{127}(3x+5)$ | `63x127` | `63` (`0.504`) | `2.94, 5.92` | `4` | `184` | `==2` | `0.353` | `0.406` | `0.053` | `0.0044 / 0.0165 / 0.0670` |
| $H_{127}(5x+1)$ | `63x127` | `63` (`0.504`) | `2.95, 5.95` | `4` | `181` | `==1` | `0.341` | `0.406` | `0.066` | `0.0024 / 0.0210 / 0.0869` |
| $H_{127}(7x+1)$ | `63x127` | `63` (`0.504`) | `2.93, 5.90` | `4` | `178` | `==1` | `0.335` | `0.404` | `0.070` | `0.0024 / 0.0223 / 0.0705` |
| $\mathrm{Rand}_{3,6}(63\!\times\!127)$ | `63x127` | `63` (`0.504`) | `2.96, 5.97` | `4` | `22` | `<=8` | `0.360` | `0.422` | `0.062` | `0.0000 / 0.0187 / 0.0802` |
| $H_{257}(3x+1 \dots 7x+1)$ | `128x257` | `128` (`0.502`) | `2.97, 5.96` | `4` | `341–357` | `==1` | `0.360–0.373` | `0.409–0.425` | `0.044–0.056` | (vs. Rand: `N4=26`, `0.376/0.452`) |

Edge-perspective degree polynomials `[C]`: $H_{\mathrm{lin}}(q\!\in\!\{3,5\})$ has $\lambda(x) = \frac{1}{6} + \frac{1}{3}x + \frac{1}{2}x^2$, $\rho(x) = x^2$; $H_{\mathrm{lin}}(7)$ has $\lambda(x) = \frac{1}{8} + \frac{3}{8}x^2 + \frac{1}{2}x^3$, $\rho(x) = x^3$ (driving a $5\times$ wider BP–MAP gap `0.058` vs. `0.011`); $B_{k=7}$ has $\lambda(x) = x^6$, $\rho(x) = \frac{1}{7}(x + x^3 + x^7 + x^{15} + x^{31} + x^{63} + x^{127})$; $H_{127}(3x+1)$ has $\lambda(x) \approx 0.040 + 0.155x + 0.265x^2 + 0.365x^3 + 0.174x^4$, $\rho(x) \approx 0.011x^3 + 0.040x^4 + 0.949x^5$. Across all five $(q, d)$ families at $p \in \{61, 127, 257\}$, $H_p(q, d)$ exhibits identical `~1.4p` 4-cycle scaling, `s_min in {1, 2}` low-noise BSC error floors (`0.0024–0.0048` at $p = 0.02$ vs. `0.0000` for $\mathrm{Rand}_{3,6}$), and uniform BP/MAP thresholds `[R]`.

---

## 3. Viterbi ML, BCJR MAP & Convolutional Free-Distance Spectrum

### Exact Trellis Collapse & Free-Distance Theorems `[P]`

Viewing $x \mapsto qx + d$ bitwise from LSB to MSB defines an exact Mealy convolutional encoder with carry update $s = q u_j + c_j$, $y_j = s \bmod 2$, $c_{j+1} = \lfloor s/2 \rfloor$, and unique strongly connected recurrent state space $\mathcal{S}_q = \{0, 1, \dots, q-1\}$ for every $d \in \mathbb{Z}$.

- **Theorem P6 (Carry-Complement Symmetry & Klein-4 Product-Trellis Collapse `[P]`):** For every odd $q \ge 3$, the Mealy encoder commutes with $(c, u) \mapsto (q-1-c, 1-u)$ on outputs $(x, y) \mapsto (\bar{x}, \bar{y})$. Consequently, the $q^2$-state product-difference trellis $\mathcal{S}_q^2$ collapses under the Klein 4-group (state swap $\times$ complement) to exactly $(q+1)^2/4$ equivalence classes (`4, 9, 16, 36` classes for $q = 3, 5, 7, 11$; for $q = 3$, just **2** off-diagonal error classes $\Delta c = 1$ and $\Delta c = 2$).
- **Theorem P7 (Catastrophicity, NAF-Weight Free-Distance Dichotomy & Boundary Self-Loops `[P]`):**
  1. **Rate-1 ($u \mapsto y$)** is **catastrophic** on infinite streams for every odd $q \ge 3$ (a weight-1 output error excites a weight-0 off-diagonal cycle of period $\mathrm{ord}_q(2)$ encoding $q^{-1} \in \mathbb{Z}_2$), while terminated integer streams have exact $d_{\mathrm{free}}^{\mathrm{rate\text{-}1}}(q, d) = 2$ (via $2^{\mathrm{ord}_q(2)} \equiv 1 \pmod q$).
  2. **Rate-$1/2$ Systematic ($u \mapsto (u, y)$)** and **Differential ($u \mapsto (u \oplus y, y) = (c \bmod 2, y)$)** are **strictly non-catastrophic** for every odd $q \ge 3$: every weight-0 off-diagonal transition forces $c_1 \equiv c_2 \pmod 2$ and strictly halves $|c_2 - c_1|$.
  3. For systematic $(u, y)$, $d_{\mathrm{free}}^{\mathrm{sys}}(q) = 3$ iff $w_{\mathrm{NAF}}(q) = 2$ ($q = 2^r \pm 1$, covering $q \in \{3, 5, 7\}$, with exact average multiplicity $\bar{A}_3(q) = \frac{3}{2q}$!), jumping to $d_{\mathrm{free}}^{\mathrm{sys}}(11) = 4$ when $w_{\mathrm{NAF}}(q) \ge 3$. For differential $(u \oplus y, y)$, $q = 3$ uniquely drops to $d_{\mathrm{free}}^{\mathrm{diff}}(3) = 2$ ($\bar{A}_2 = 1/6$, witnessed by $x_1 = 2, x_2 = 1$ having identical carry parities $x \oplus y = (101)_2$!).
  4. **Transient Boundary Self-Loop Theorem:** Whenever $d < 0$ ($c = -1$ has a $u = 0$ self-loop) or $d \ge q$ ($c = q$ has a $u = 1$ self-loop), the expanded trellis retains a persistent non-merging boundary survivor (`AvgM_all = 39.5`), whereas on the recurrent core $\mathcal{S}_q$ all $d$ for fixed $q$ have **identical** merge depth and Viterbi/BCJR BER.

### Exact Product-Trellis Spectrum & Viterbi/BCJR Decoding Tables `[C]`

| $q$ | Klein-4 Classes | Rate-1 $d_{\mathrm{free}} / L_{\min}$ | Sys $(u,y)$ $d_{\mathrm{free}} / L_{\min}$ & $\bar{A}[d_{\mathrm{free}}\!..\!+3]$ | Diff $(u\!\oplus\!y, y)$ $d_{\mathrm{free}} / L_{\min}$ & $\bar{A}[d_{\mathrm{free}}\!..\!+2]$ |
| :---: | :---: | :---: | :--- | :--- |
| `3` | `4` (`2` off) | `2 / 2` (cat.) | `3 / 2` : `[0.5000, 0.9167, 1.4583, 2.3958]` | `2 / 2` : `[0.1667, 0.8333, 1.0417]` |
| `5` | `9` (`6` off) | `2 / 3` (cat.) | `3 / 3` : `[0.3000, 0.7000, 1.3000, 2.4750]` | `3 / 3` : `[0.4500, 0.8000, 1.6063]` |
| `7` | `16` (`12` off) | `2 / 4` (cat.) | `3 / 4` : `[0.2143, 0.6429, 1.1964, 2.5357]` | `3 / 3` : `[0.2500, 0.6607, 1.4330]` |
| `11` | `36` (`30` off) | `2 / 6` (cat.) | `4 / 4` : `[0.6136, 0.9659, 1.9659, 4.3892]` | `4 / 4` : `[0.4432, 0.9602, 1.8849]` |

Exact BSC($p$) Viterbi ML vs. Log-Domain BCJR MAP BER & Merge Depth (single-step $n = 64$, 1500 blocks; joint-shift odd Syracuse $T(x)$, $n = 32$, 600 blocks):

| Family | Single $p\!=\!.01$ Vit / BCJR | Single $p\!=\!.10$ Vit / BCJR | Single $p\!=\!.20$ Vit / BCJR | Single $p\!=\!.30$ Vit / BCJR | Merge `all/rec` ($p\!=\!.01$, `P99rec`) | Syracuse $T(x)$ $p\!=\!.10$ Vit / BCJR (`v2_Acc`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | `.00064 / .00053` | `.0610 / .0563` | `.2046 / .1823` | `.3342 / .2991` | `2.50 / 2.50` (`6`) | `.0665 / .0578` (`96.0%`) |
| `3x-1` | `.00065 / .00067` | `.0623 / .0564` | `.2077 / .1840` | `.3338 / .3004` | `39.51 / 2.51` (`6`) | `.0619 / .0558` (`97.2%`) |
| `3x+5` | `.00049 / .00047` | `.0624 / .0558` | `.2038 / .1834` | `.3344 / .2994` | `39.49 / 2.51` (`6`) | `.0575 / .0533` (`96.2%`) |
| `5x+1` | `.00047 / .00046` | `.0577 / .0515` | `.2108 / .1867` | `.3388 / .2976` | `3.99 / 3.99` (`8`) | `.0680 / .0617` (`94.7%`) |
| `7x+1` | `.00031 / .00030` | `.0610 / .0544` | `.2143 / .1868` | `.3419 / .2996` | `5.15 / 5.15` (`10`) | `.0591 / .0533` (`96.2%`) |

BCJR MAP strictly outperforms Viterbi ML by `10–12%` at high noise ($p = 0.20\text{--}0.30$), low-noise BER scales directly with $\bar{A}_3(q) = 3/(2q)$ (`3x+1 > 5x+1 > 7x+1`), and `3x+1`, `3x-1`, and `3x+5` are statistically identical on both single-step and joint-shift Syracuse decoding `[R]`.

---

## 4. Real-Cycle QC-LDPC & Tail-Biting Trellis Atlas

Exhaustive primitive search ($\gcd(x_{\min}, |d|) = 1$, odd $x \le 400{,}000$, `__int128`-verified) recovers **212 primitive real cycles** of $3x+d$ for odd $|d| \le 199$, $L \ge 5$ ($L \in [5, 80]$): **92 Stratum A** ($x_{\min} < |d|$, all with $d > 0$) and **120 Stratum B** ($x_{\min} \ge |d|$: 41 with $d > 0$, 79 with $d < 0$), plus the **3 primitive cycles** of $5x+1$ ($L = 2, 3, 3$ at $x_{\min} = 1, 13, 17$) and **0** nontrivial cycles ($L \ge 2$) of $7x+1$.

- **Theorem P8 (Exact Emptiness of Stratum A for $d < 0$ `[P]`):** For any $d < 0$ and any positive cycle of $T_{3,d}$, minimality of $x_{\min}$ forces $T_{3,d}(x_{\min}) = (3x_{\min} - |d|)/2^{v} \ge x_{\min} \implies 3x_{\min} - |d| \ge 2x_{\min} \implies x_{\min} \ge |d|$. Thus Stratum A is identically empty for all $d < 0$ (`0` cycles observed `[C]`).

For every cycle $\mathbf{v}$, we form the binary drop vector $b_t = \mathbf{1}_{v_t \ge 2}$ and its $L \times L$ cyclic circulant QC-LDPC matrix $H(\mathbf{v})_{ij} = b_{(j-i)\bmod L}$, computing five strictly rotation-invariant invariants (verified across all $L$ rotations of all 215 cycles to **`max_err = 0.00e+00`**, with exact `rank == L - deg gcd(b(x), x^L+1)` passing 100% `[C]`): Tanner 4-cycle density $N_4/L$, $\mathbb{F}_2$-rate $R(\mathbf{v})$, exact random-order BEC peeling threshold $\epsilon_{\mathrm{peel}}(\mathbf{v})$, exact tail-biting 3-state Collatz Viterbi distance $d_{\mathrm{TBV}}(\mathbf{v})$ to nontrivial codewords, and tail-biting bigram Markov trellis entropy $H_{\mathrm{trellis}}(\mathbf{v})$. Each cycle is compared against $K = 100$ exact uniform $\mathrm{Geom}(1/2)$ cyclic bridges $\mathcal{G}(L, S)$ and $K = 100$ uniform multiset permutations $\mathcal{P}(\mathbf{v})$:

| Stratum ($n$) | `N4/L` $z_G / z_P$ (`pct_G/P`) | `Rate_F2` $z_G / z_P$ (`pct_G/P`) | `eps_peel` $z_G / z_P$ (`pct_G/P`) | `d_TBV` $z_G / z_P$ (`pct_G/P`) | `H_trellis` $z_G / z_P$ (`pct_G/P`) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **ALL $3x+d$ (212)** | `+0.01±.07 / +0.02±.08` (`50.0/49.3%`) | `-0.03±.07 / +0.09±.08` (`49.4/51.4%`) | `-0.05±.07 / -0.04±.08` (`48.1/49.2%`) | `+0.03±.07 / -0.00±.07` (`51.0/50.4%`) | `+0.08±.06 / +0.03±.06` (`51.4/49.6%`) |
| **Stratum A, $d>0$ (92)** | `-0.09±.09 / -0.09±.10` (`48.8/47.6%`) | `-0.06±.10 / +0.03±.12` (`48.8/50.9%`) | `-0.03±.09 / +0.02±.10` (`49.9/50.8%`) | `-0.00±.11 / -0.00±.11` (`51.2/50.9%`) | `+0.17±.08 / +0.04±.09` (`53.0/49.1%`) |
| **Stratum B, all (120)** | `+0.08±.10 / +0.10±.12` (`50.9/50.6%`) | `-0.01±.09 / +0.13±.11` (`49.8/51.8%`) | `-0.06±.10 / -0.09±.11` (`46.8/48.0%`) | `+0.05±.09 / -0.00±.08` (`50.9/50.1%`) | `+0.01±.09 / +0.01±.09` (`50.2/50.0%`) |
| **Stratum B, $d>0$ (41)** | `-0.00±.15 / +0.10±.20` (`49.4/51.8%`) | `-0.05±.15 / +0.21±.16` (`48.3/54.5%`) | `-0.02±.18 / -0.16±.20` (`46.6/48.2%`) | `+0.22±.17 / +0.16±.15` (`56.0/55.9%`) | `-0.03±.16 / +0.03±.16` (`48.9/52.3%`) |
| **Stratum B, $d<0$ (79)** | `+0.12±.13 / +0.10±.15` (`51.7/49.9%`) | `+0.02±.12 / +0.10±.14` (`50.6/50.5%`) | `-0.08±.12 / -0.05±.13` (`46.9/47.9%`) | `-0.04±.10 / -0.09±.09` (`48.3/47.1%`) | `+0.03±.11 / +0.01±.10` (`50.8/48.8%`) |

Raw Stratum A vs. Stratum B shifts (e.g., `N4/L` mean `372.3` vs. `46.9`, `eps_peel` `0.437` vs. `0.625`) are 100% explained by larger $(L, S/L)$ in Stratum A; once conditioned on $(L, S)$ or the multiset $\mathbf{v}$, **every single coding-theoretic anomaly disappears** (`|z| < 1.3 SE` globally, all global percentiles within `48.1%–51.4%`) `[R]`.

Spotlight individual primitive cycles (spanning Stratum A, Stratum B, $d < 0$, $d > 0$, longest cycles, and $5x+1$ `[C]`):

| Family ($d$) | $(L, S)$ | $x_{\min}$ | Str | `N4/L` | `Rate_F2` | `eps_peel` | `d_TBV` | `H_trellis` | $z_G(N_4/L)$ | $z_P(H_{\mathrm{trel}})$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x-1` (`-1`) | `(7, 11)` | `17` | B | `0.00` | `0.1429` | `1.0000` | `0.1429` | `0.6935` | `-0.64` | `-0.70` |
| `3x+5` (`+5`) | `(17, 27)` | `187` | B | `8.00` | `0.0588` | `0.4985` | `0.1471` | `0.9360` | `-0.72` | `+0.70` |
| `3x+5` (`+5`) | `(17, 27)` | `347` | B | `21.00` | `0.0000` | `0.4279` | `0.1176` | `0.9768` | `+0.13` | `+0.63` |
| `3x+11` (`+11`) | `(8, 14)` | `13` | B | `5.00` | `0.6250` | `0.4219` | `0.1875` | `1.0000` | `+0.35` | `+0.58` |
| `3x+125` (`+125`) | `(74, 118)` | `899` | B | `1145.50` | `0.0000` | `0.1875` | `0.1216` | `0.9222` | `-1.16` | `+0.70` |
| `3x+139` (`+139`) | `(74, 136)` | `11` | A | `8871.00` | `0.0000` | `0.1118` | `0.1486` | `0.9682` | `+3.19` | `-1.09` |
| `3x+143` (`+143`) | `(80, 140)` | `7` | A | `2940.00` | `0.0750` | `0.1494` | `0.1250` | `0.9681` | `-0.79` | `+0.51` |
| `3x-181` (`-181`) | `(43, 68)` | `3605` | B | `672.00` | `0.0000` | `0.2262` | `0.1512` | `0.9879` | `+1.84` | `+0.59` |
| `5x+1` (`+1`) | `(2, 5)` | `1` | B | `0.00` | `0.0000` | `1.0000` | `0.2500` | `0.0000` | `-0.94` | `+0.00` |
| `5x+1` (`+1`) | `(3, 7)` | `13` | B | `0.00` | `0.0000` | `1.0000` | `0.1667` | `0.6667` | `-0.50` | `+0.00` |
| `5x+1` (`+1`) | `(3, 7)` | `17` | B | `0.00` | `0.3333` | `1.0000` | `0.1667` | `0.6667` | `-0.40` | `+0.00` |

---

## Structural Barrier Theorem `[P]`

**Theorem P9 (Modern Channel-Coding Blindness Barrier `[P]`):** No invariant derived from Arıkan polar scaling ($\mu, Z(W_N^{(i)})$), LDPC Tanner graphs ($g, N_4, s_{\min}, \epsilon_{\mathrm{BP}}^*, \epsilon_{\mathrm{MAP}}^*$), $q$-state ripple-carry convolutional trellises ($d_{\mathrm{free}}, \bar{A}_w$, Viterbi/BCJR BER, recurrent merge depth), or QC-LDPC/tail-biting cycle factor graphs can separate $3x+1$ from cycle-bearing $3x-1$ or $3x+5$ globally. **Proof:** (i) All 2-adic Syracuse bit-observation and valuation channels and $B_k(q, d)$ parity graphs are algebraically invariant across all odd $(q, d)$ (Theorems P2, P4); (ii) the carry channel $W_{\mathrm{carry}}^{(q,d)}(k)$, linearized Tanner graph $H_{\mathrm{lin}}(q,k,T)$, and recurrent convolutional trellis $\mathcal{S}_q$ depend asymptotically only on $q$, with $d$ entering purely as an $O(|d|\cdot 2^{-k})$ boundary perturbation or initial carry $c_0 = d$ (Theorems P1, P3, P6, P7); (iii) on actual real cycles, QC-LDPC and tail-biting trellis invariants probe only local cyclic correlations of $b_t = \mathbf{1}_{v_t \ge 2}$, which match random bridges $\mathcal{G}(L, S)$ to within sampling noise, remaining blind to the global Archimedean divisibility condition $(2^S - 3^L) \mid C(\mathbf{v})$.

---

## Verdict

**ELIMINATED (FAST-KILL PASS) — Continent `C393` (Test `420`) Closed.**  
Modern channel coding (Arıkan polarization, LDPC belief propagation, Viterbi/BCJR convolutional trellises, and QC-LDPC real-cycle factor graphs) yields clean, exact algebraic structure theorems (`P1–P9`) characterizing Collatz arithmetic as a $q$-state Mealy encoder and $\mathrm{BEC}(1/q)$/$\mathrm{BSC}(1/4)$ channel family, but is **provably $d$-blind asymptotically and empirically null on the full real-cycle atlas**. No Lean formalization is warranted; advance immediately to the next continent.

---

## Reproducibility

Four self-contained C11 (`-O2 -Wall -Wextra -Werror -std=c11 ... -lm`) binaries orchestrated by a single replay script under `ulimit -v 240000` and `timeout 12s` per binary (all exit code `0`):
- `polar` (`1.13 s`): exact $\mathrm{BEC}(1/q)$ polarization ($N \le 2^{16}$), finite-$k$ carry & 2-adic valuation verification, and $Q = 16$ certified Tal–Vardy degrading/upgrading polar transforms ($N \le 2^{10}$).
- `ldpc` (`1.10 s`): exact girth, $N_4$, $(\lambda, \rho)$, $\mathbb{F}_2$-rank, $s_{\min}$, BEC peeling BP vs. $\mathbb{F}_2$-RREF MAP thresholds, and damped Sum-Product LLR BP on $H_{\mathrm{lin}}$, $B_{k=7}$, $H_p$ ($p \in \{61, 127, 257\}$), and $\mathrm{Rand}_{3,6}$.
- `viterbi` (`3.28 s`): exact Klein-4 product-trellis collapse, catastrophicity, $d_{\mathrm{free}}$, average weight enumerators $\bar{A}_w$, and single-step + joint-shift Syracuse Viterbi ML vs. log-domain BCJR MAP decoding.
- `atlas` (`4.76 s`): exhaustive primitive cycle discovery (`212` $3x+d$ cycles for $|d| \le 199, L \ge 5$, plus `3` $5x+1$ cycles), `0.00e+00` rotation-invariance check, `rank == poly_gcd` cross-check, and $K = 100$ matched $\mathcal{G}(L, S)$ and $\mathcal{P}(\mathbf{v})$ stratified comparisons.

---

# Part II — Continent 394 (Elimination Filter Test 421): Graph Coloring, Chromatic Polynomials, Stanley Acyclic Orientations & Fractional / Vizing Edge Colorings

# Wave 182A-B — Continent C394 (Test 421): Graph Coloring, Chromatic Polynomials, Stanley Acyclic Orientations & Fractional/Edge Colorings

**Epistemic Tags:** `[P]` Proved theorem | `[C]` Exact verified computation | `[R]` Refuted hypothesis | `[H]` Heuristic/structural interpretation.

## Executive Summary & Structural Barrier

We subject the Collatz conjecture ($3x+1$), accelerated odd Syracuse maps $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$ across $(q,d)\in\{(3,1),(3,-1),(3,5),(5,1),(7,1)\}$, and the primitive real-cycle atlas ($3x+d$ for odd $|d|\le 199$, $L\ge 5$, plus $5x+1, 7x+1$) to four orthogonal graph-coloring instruments: exact chromatic polynomials and Stanley acyclic-orientation counts, exact primal-dual fractional chromatic numbers, Vizing edge-coloring / Alon–Tarsi list-coloring / total-coloring classification, and rotation-invariant cycle visibility and valuation-mismatch graphs against matched random bridges.

**Core Finding — Four-Layer Coloring Barrier `[P]`/`[R]`:** No chromatic polynomial, chromatic root bound, Stanley acyclic-orientation count, fractional chromatic gap, Vizing Class-2 overfull obstruction, or rotation-invariant cycle-coloring invariant yields a global obstruction to nontrivial $3x+1$ cycles or divergent trajectories. Four exact barriers lock the entire continent:
1. **Universal $2$-Adic Collapse `[P]`:** By the Lagarias–Bernstein parity-vector isometry, the true $2$-adic Syracuse lift graph satisfies $\Lambda_k(q,d)\cong\Lambda_k(1,1)$ for *every* odd $(q,d)$ and $k\ge 1$. Pure $2$-adic chromatic invariants cannot even separate $3x+1$ from $x+1$ or $5x+1$.
2. **Modular $d$-Invariance & $q$-Duality `[P]`:** For every odd prime $p\nmid 2qd$, the undirected modular Terras graph satisfies $U_p^{(q,d)}\cong U_p^{(q,1)}$ and $U_p^{(q,1)}\cong U_p^{(4q^{-1}\bmod p, 1)}$, making every graph invariant blind to $3x+1$ vs $3x-1$ vs $3x+5$ (and even identifying $U_{11}^{(3,1)}\cong U_{11}^{(5,1)}$ and $U_{17}^{(3,1)}\cong U_{17}^{(7,1)}$).
3. **Pseudoforest & Outerplanar Collapse `[P]`:** All deterministic functional Collatz graphs ($U_k^{(q,d)}$, $S_N(q,d)$) are pseudoforests whose chromatic roots lie strictly on $\{0\}\cup\{|t-1|=1\}$, whose squares $U^2$ are almost always $\chi=\chi_f=\omega$, whose choosability gap is identically $0$ ($\mathrm{ch}=\chi$), and which are Vizing Class 1 whenever $\Delta\ge 3$. Likewise, every cyclic horizontal visibility graph $G_{\mathrm{vis}}(\mathbf{v})$ is outerplanar, forcing $\chi\le 3$, Vizing Class 1 ($0/207$ Class 2), and an exact face-product chromatic polynomial.
4. **Matched-Bridge Statistical Null `[C]`/`[R]`:** Across all $N=207$ primitive $3x+d$ real cycles ($L\ge 5$), once $(L,S)$ is controlled via matched uniform $\mathrm{Geom}(1/2)$ bridges $\mathcal{G}(L,S)$ or multiset permutations $\mathcal{P}(\mathbf{v})$, every chromatic/Stanley/entropy metric on $G_{\mathrm{vis}}(\mathbf{v})$ and $G_{\mathrm{jump}}(\mathbf{v})$ is statistically indistinguishable from random ($|t|\le 1.91$ globally; $|t|\le 0.74$ across all $N=115$ Stratum-B cycles $x_{\min}\ge |d|$, and $|t|\le 0.27$ vs $\mathcal{G}$ on the $N=39$ Stratum-B $d>0$ cycles).

---

## 1. Exact Chromatic Polynomials, Roots & Stanley Acyclic Orientations

### Proved Structural Theorems `[P]`

- **Theorem 1.1 (Pseudoforest Chromatic, Stanley & Unit-Circle Law) `[P]`:** Let $U$ be the underlying simple undirected graph of any finite functional digraph (including canonical mod-$2^k$ Syracuse graphs $U_k^{(q,d)}$ on $\{1,3,\dots,2^k-1\}$ and finite-window integer graphs $S_N(q,d)$). Every connected component $C$ of size $m$ is either a tree ($\chi_C(t)=t(t-1)^{m-1}$, $a(C)=2^{m-1}$) or unicyclic with unique cycle length $\ell\ge 3$:
  $$\chi_C(t)=(t-1)^{m-\ell}\big((t-1)^\ell+(-1)^\ell(t-1)\big),\qquad a(C)=(-1)^m\chi_C(-1)=2^{m-\ell+1}(2^{\ell-1}-1).$$
  Every chromatic root of $U$ lies in $\{0\}\cup\{t\in\mathbb{C}:|t-1|=1\}$, with $\max|z|=2$ iff $U$ contains an odd cycle (real root $t=2$), $\max|z|=2\cos(\frac{\pi}{2(\ell_{\max}-1)})<2$ if all cycles are even, and $\max|z|=1$ if $U$ is a forest.
- **Theorem 1.2 (Lagarias–Bernstein Universal $(q,d)$-Invariance of $\Lambda_k(q,d)$) `[P]`:** Define the true $2$-adic Syracuse lift graph $\Lambda_k(q,d)$ on $(\mathbb{Z}/2^k\mathbb{Z})^\times$ ($n=2^{k-1}$) with edge $\{x,y\}$ iff $\exists X\equiv x\pmod{2^k}$ such that $T_{q,d}(X)\equiv y\pmod{2^k}$ (or vice versa), and core $\Lambda_k^\circ(q,d)$ restricting lifts to $v_2(qx+d)\le k-2$. Because the Lagarias–Bernstein parity-vector map $Q_{q,d}:\mathbb{Z}_2\to\mathbb{Z}_2$ is a $2$-adic isometry conjugating $T_{q,d}$ to the parameter-free binary shift, $Q_{q,d}\bmod 2^k$ induces exact graph isomorphisms
  $$\Lambda_k(q,d)\cong\Lambda_k(1,1)\qquad\text{and}\qquad \Lambda_k^\circ(q,d)\cong\Lambda_k^\circ(1,1)\qquad \forall\text{ odd }q,d,\;\forall k\ge 1.$$
  Moreover, the two residues with $v_2(qx+d)\ge k-1$ are universal vertices $\{u_1,u_2\}$ in $\Lambda_k$, giving exact universal-apex factorization $\chi_{\Lambda_k}(t)=t(t-1)\,\chi_{\Lambda_k-\{u_1,u_2\}}(t-2)$.
- **Theorem 1.3 (Modular Affine $d$-Invariance & Time-Reversal $q$-Duality) `[P]`:** Let $U_p^{(q,d)}$ be the underlying simple undirected graph of the $2$-branch Terras digraph $x\mapsto 2^{-1}x$ and $x\mapsto 2^{-1}(qx+d)$ on $\mathbb{Z}/p\mathbb{Z}$. For every odd prime $p\nmid 2qd$:
  1. Scaling $x\mapsto dx\pmod p$ yields an exact isomorphism $U_p^{(q,d)}\cong U_p^{(q,1)}$.
  2. Reversing the bijection $\phi_1(x)=2^{-1}(qx+1)$ to $\phi_1^{-1}(y)=2^{-1}(4q^{-1}y-2q^{-1})$ yields $U_p^{(q,1)}\cong U_p^{(q',1)}$ whenever $qq'\equiv 4\pmod p$.

### Exact Chromatic Polynomial & Root Verification `[C]`

An exact C11 Deletion–Contraction solver (`inst1_chrom_poly.c`, using `__int128`, biconnected splitting, degree-1/2 & universal-apex reductions, dense addition–contraction, and hash memoization) was independently cross-checked against Björklund–Husfeldt ranked Zeta subset-convolution ($n\le 17$), direct brute-force proper $k$-coloring counts ($k=1,2,3,4$ for $n\le 13$; $k=1,2,3$ for $n\le 19$), and Theorem 1.1 closed forms (`0` mismatches across all 69 graphs). **Huh's log-concavity theorem** ($c_j^2\ge c_{j-1}c_{j+1}$) and **Jackson's zero-free interval** $(1, 32/27]$ held on $100\%$ of graphs; all root moduli stayed $\le 0.126\times$ Sokal's bound $7.9639\,\Delta(G)$ (Aberth–Ehrlich residuals $<10^{-10}$).

| Graph Family | $n$ | $m$ | $\Delta$ | $\chi$ | $\chi_G(3)$ | Stanley $a(G)=|\chi_G(-1)|$ | $\max\|z\|$ | $\max\|z\|/(7.9639\Delta)$ | $r_{\max}$ | Structure / Symmetry |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| $U_5(3x+1)$ | 16 | 15 | 3 | 2 | 98,304 | 32,768 | 1.0000 | 0.042 | 1.0000 | Forest ($T=1$) |
| $U_5(3x-1)$ | 16 | 14 | 3 | 2 | 147,456 | 16,384 | 1.0000 | 0.042 | 1.0000 | Forest ($T=2$) |
| $U_5(3x+5)$ | 16 | 14 | 3 | 2 | 152,064 | 15,872 | 1.9021 | 0.080 | 1.0000 | $2T + U(C_6)$ |
| $U_5(5x+1)$ | 16 | 14 | 3 | 3 | 110,592 | 12,288 | 2.0000 | 0.084 | 2.0000 | $2T + U(C_3)$ |
| $\Lambda_4(\text{univ})$ | 8 | 22 | 7 | 5 | 0 | 15,000 | 4.0001 | 0.072 | 3.0000 | $(q,d)$-invariant |
| $\Lambda_4^\circ(\text{univ})$ | 8 | 13 | 5 | 3 | 6 | 1,818 | 2.8251 | 0.071 | 2.8251 | $(q,d)$-invariant |
| $\Lambda_5(\text{univ})$ | 16 | 65 | 15 | 6 | 0 | 63,672,509,520 | 5.7127 | 0.048 | 5.3051 | $(q,d)$-invariant |
| $\Lambda_5^\circ(\text{univ})$ | 16 | 42 | 10 | 4 | 0 | 1,142,680,776 | 4.0153 | 0.050 | 3.0566 | $(q,d)$-invariant |
| $U_5(3x+1)$ | 5 | 5 | 3 | 2 | 36 | 28 | 1.7321 | 0.072 | 1.0000 | $d\in\{\pm 1\}$ iso |
| $U_7(3x+1)$ | 7 | 10 | 4 | 3 | 18 | 378 | 2.0000 | 0.063 | 1.0000 | $d\in\{\pm 1,5\}$ iso |
| $U_{11}(3x+1)$ | 11 | 18 | 4 | 3 | 48 | 55,944 | 2.6258 | 0.082 | 2.6258 | $\cong U_{11}(5x+1)$ |
| $U_{13}(3x+1)$ | 13 | 22 | 4 | 3 | 126 | 633,462 | 2.5343 | 0.080 | 2.4843 | $d$-inv; $q=3,5,7$ distinct |
| $U_{17}(3x+1)$ | 17 | 30 | 4 | 3 | 474 | 94,308,786 | 2.6699 | 0.084 | 2.0000 | $\cong U_{17}(7x+1)$ |
| $U_{19}(3x+1)$ | 19 | 34 | 4 | 3 | 138 | 712,813,914 | 2.7516 | 0.086 | 2.6574 | $d$-inv; $q=3,5,7$ distinct |
| $U_{19}(5x+1)$ | 19 | 34 | 4 | 3 | 594 | 1,336,593,042 | 2.6456 | 0.083 | 2.0000 | $a(G)$ peak at $p=19$ |
| $U_{19}(7x+1)$ | 19 | 34 | 4 | 3 | 258 | 1,249,847,538 | 2.8313 | 0.089 | 2.8313 | Largest real root |
| $S_{24}(3x+1)$ | 24 | 19 | 3 | 2 | 127,401,984 | 524,288 | 1.0000 | 0.042 | 1.0000 | Forest ($T=5$) |
| $S_{24}(3x+5)$ | 24 | 17 | 3 | 3 | 214,990,848 | 98,304 | 2.0000 | 0.084 | 2.0000 | $7T + U(C_3:\{23,29,37\})$ |
| $S_{24}(5x+1)$ | 24 | 14 | 2 | 3 | 725,594,112 | 12,288 | 2.0000 | 0.126 | 2.0000 | $10T + U(C_3:\{17,43,27\})$ |

Representative exact chromatic polynomials `[C]`:
- $\chi_{\Lambda_4(\text{univ})}(t) = t^8 - 22t^7 + 203t^6 - 1014t^5 + 2944t^4 - 4928t^3 + 4352t^2 - 1536t$.
- $\chi_{U_7(3x+1)}(t) = t^7 - 10t^6 + 42t^5 - 95t^4 + 122t^3 - 84t^2 + 24t$.
- $\chi_{U_{11}(3x+1)}(t) = t^{11} - 18t^{10} + 150t^9 - 765t^8 + 2651t^7 - 6528t^6 + 11555t^5 - 14469t^4 + 12195t^3 - 6192t^2 + 1420t$.

---

## 2. Chromatic Number, Exact Fractional Chromatic LP & Imperfection Gaps

### Proved Theorem `[P]`

- **Theorem 2.1 (Exact Chromatic & Fractional-Chromatic Dichotomy for Functional-Graph Squares) `[P]`:** Let $U$ be any finite functional graph (pseudoforest) and $U^2$ its distance-$2$ square. For every connected component $C$:
  1. If $C$ is a tree, $C^2$ is **chordal** (leaves in decreasing depth form a perfect elimination ordering), hence strongly perfect with $\chi(C^2)=\chi_f(C^2)=\omega(C^2)=\Delta(C)+1$.
  2. If $C$ is unicyclic with cycle length $\ell\in\{3,4,5\}$, then $\chi(C^2)=\chi_f(C^2)=\omega(C^2)=\max(\Delta(C)+1,\ell)$.
  3. If $C$ is unicyclic with $\ell\ge 6$ and $\Delta(C)\ge 3$, then $C_\ell^2$ is $4$-colorable ($\ell=3a+4b$) and BFS extension uses $\le\Delta(C)+1$ colors, so $\chi(C^2)=\chi_f(C^2)=\omega(C^2)=\Delta(C)+1$.
  4. If $C=C_\ell$ is a pure cycle ($\Delta(C)=2$, $\ell\ge 6$), then $\omega(C^2)=3$, $\chi_f(C^2)=\ell/\lfloor\ell/3\rfloor$, and $\chi(C^2)=3+\mathbf{1}_{3\nmid\ell}$.
  Hence $\chi(U^2)>\omega(U^2)$ occurs *iff* $\Delta(U)=2$ and $U$ has a pure cycle $C_\ell$ with $\ell\ge 7, 3\nmid\ell$.

### Exact Primal-Dual Fractional Chromatic Census `[C]`

Using Tomita pivoting for $\omega(G)$, DSATUR branch-and-bound for $\chi(G)$, and lexicographic Revised Simplex Column Generation with an exact MWIS pricing oracle (`inst2_frac_chrom.c`), we certified $|\chi_f(G)-\omega_f(G)|<10^{-17}$ across all 74 graphs ($n\le 32$).

| Family | Graphs Tested | Imperfect ($\chi>\omega$) | Strict $\chi_f>\omega$ | Notable Exact Separations ($\omega < \chi_f \le \chi$) |
|---|---:|---:|---:|---|
| $G^2(U_k^{(q,d)})$ ($k=4,5,6$) | 15 | **0 / 15** | **0 / 15** | All exact $\omega=\chi_f=\chi\in\{3,4,5\}$ (confirms Thm 2.1) |
| $C_k^{(q,d)}$ top-bit carry ($k=4,5,6$) | 15 | **0 / 15** | **0 / 15** | All exact $\omega=\chi_f=\chi\in\{3,4\}$ |
| $G^2(U_p^{(q,d)})$ ($p=7..23$) | 18 | **2 / 18** | **2 / 18** | $G^2(U_{19},3x+1)$: $6 < 13/2 < 7$; $G^2(U_{23},3x+1)$: $6 < 7 = 7$ |
| $I_p^{(q,d)}$ orbit-interf. ($p=7..23$) | 18 | **6 / 18** | **6 / 18** | $I_{11},I_{17}(3x+1)$: $3<11/3<4$; $I_{11},I_{17}(5x+1),I_{13},I_{23}(7x+1)$: $3<7/2<4$ |
| $\Lambda_k,\Lambda_k^\circ$ ($k=3..6$) | 8 | **4 / 8** | **4 / 8** | $\Lambda_5$: $5<17/3<6$ ($\Lambda_5^\circ:3<11/3<4$); $\Lambda_6$: $6<61/10<7$ ($\Lambda_6^\circ:4<41/10<5$) |

**Why Imperfection Fails as an Obstruction `[R]`:** Genuine three-way gaps $\omega < \chi_f < \chi$ emerge cleanly in $G^2(U_p)$, $I_p$, and $\Lambda_k$ ($k\ge 5$), but *every* imperfect graph in the table is either $(q,d)$-invariant ($\Lambda_5, \Lambda_6$) or $d$-invariant for $p\nmid d$ ($G^2(U_p)$, $I_p$), proving that odd-hole/antihole imperfection reflects local affine expansion rather than global integer cycle existence. (Notably, $I_{11}(3x+1)$ has $\chi_f=11/3$ while $I_{11}(5x+1)$ has $\chi_f=7/2$, breaking the $U_{11}$ time-reversal duality because co-target edges $\{x,qx+d\}$ break $\phi_1\leftrightarrow\phi_1^{-1}$, yet preserving exact $d$-invariance.)

---

## 3. Vizing Class 1/2, Overfull Subgraphs, Alon–Tarsi Choosability & Total Coloring

### Proved Theorems `[P]`

- **Theorem 3.1 (Exact Vizing Dichotomy for Functional Graphs) `[P]`:** A finite functional graph $U$ is **Vizing Class 2** ($\chi'(U)=\Delta(U)+1$) *iff* $\Delta(U)=2$ and $U$ contains an odd cycle $C_{2r+1}$ (an overfull subgraph with $|E|=2r+1>2r$). For every functional graph with $\Delta\ge 3$ (or bipartite), greedy tree extension from a $3$-edge-colored odd cycle with one attachment vertex of degree $\ge 3$ certifies **Class 1** ($\chi'(U)=\Delta(U)$).
- **Theorem 3.2 (Zero List-Coloring Gap on All Functional Graphs) `[P]`:** Every finite functional graph $U$ is chromatic-choosable: $\mathrm{ch}(U)=\chi(U)\in\{1,2,3\}$. Indeed, odd-cycle components have degeneracy $2$ ($\chi=3\le\mathrm{ch}\le 3$), while even-cycle components admit an orientation with $\Delta^+(D)=1$ (cycle oriented cyclically, trees toward the cycle) having $EE(D)=2\neq 0=EO(D)$, proving $\mathrm{ch}(U)\le 2$ by the Alon–Tarsi theorem.
- **Theorem 3.3 (Generic Modular Edge Count & Non-Overfullness) `[P]`:** For every odd prime $p>3$ with $p\nmid 2qd(q-1)(q-2)(q+2)(q-4)$, the two Terras permutations $\phi_0,\phi_1$ lose exactly $4$ arcs (two fixed points $0, d/(2-q)$, one parallel edge $-d/(q-1)$, one antiparallel pair $2d/(4-q)$), yielding $|E(U_p^{(q,d)})|=2p-4$, $\Delta=4$, and deficiency $4\lfloor p/2\rfloor-(2p-4)=2>0$.

### Exact Edge, List & Total Coloring Results `[C]`

Via exact Hilton–Chetwynd overfull checks, Kempe-chain + star-symmetry-broken exact $\Delta$-edge-coloring, spanning-forest cycle-space $EE(D)-EO(D)$ Alon–Tarsi certification, and DSATUR total coloring (`inst3_edge_list.c`):
- **Modular $U_p^{(q,d)}$ ($p\in\{5,7,11,13,17,19,23,29,31\}$, 28 distinct graphs):** **27/28 Class 1** ($\chi'=\Delta$). The **sole** Class-2 exception is $U_5(7x+1)$ ($q\equiv 2\pmod 5$ eliminates the $\phi_1$ fixed point, creating an overfull graph `OVF(5,7)` at $\Delta=3$, $\chi'=4$). Every $p\ge 7$ tested ($24/24$) is Class 1.
- **Zero List-Coloring Gap on $U_p$ ($p\le 19$, 19/19 certified):** All 19 graphs satisfy $\mathrm{ch}(U_p)=\mathrm{AT}(U_p)=\chi(U_p)$, including nontrivial Alon–Tarsi certificates where $\mathrm{degen}(U_p)=3=\chi(U_p)$: $U_{13}(7x+1)$ ($EE-EO=-1$), $U_{17}(5x+1)$ ($+3$), $U_{19}(5x+1)$ ($+18$), and $U_{19}(7x+1)$ ($-2$).
- **2-Adic & Finite-Window Graphs:** $21/21$ of $\{U_k, \Lambda_k, \Lambda_k^\circ\}_{k=3}^5$ are Class 1. Among $20$ finite-window graphs $S_N$ ($N\in\{12,16,20,24\}$), $19/20$ are Class 1; the unique Class-2 witness is $S_{24}(5x+1)$ (`OVF(3,3)` from the $5x+1$ cycle $\{17,43,27\}$ at $\Delta=2$, directly realizing Theorem 3.1). Meanwhile $S_{24}(3x+5)$ also contains a $3$-cycle ($\{23,29,37\}$) but has $\Delta=3$, so it stays Class 1.
- **Total Coloring:** $100\%$ of tested graphs ($n\le 19$) obey Behzad–Vizing's conjecture ($\chi''\in\{\Delta+1,\Delta+2\}$); all $U_p$ with $p\in\{7..19\}$ are Type 1 ($\chi''=\Delta+1$), while Type 2 appears only on elementary exceptions ($K_4$ in $U_5(3x+5)$ and $\Lambda_3$, $2K_2$ in $U_3(3x-1)$, $C_4$-bearing $U_4(3x+5)$).

| Graph | $n$ | $m$ | $\Delta$ | $\chi'$ (Vizing Class) | Overfull Witness | $\chi$ | $\mathrm{degen}$ | Choosability Cert | Total $\chi''$ |
|---|---:|---:|---:|---|---|---:|---:|---|---|
| $U_5(3x+1)$ | 5 | 5 | 3 | 3 (Class 1) | none | 2 | 2 | $\mathrm{ch}=2$ (`AT`: $d=2$) | Type 1 (4) |
| $U_5(7x+1)$ | 5 | 7 | 3 | **4 (Class 2)** | `OVF(5,7)` | 3 | 2 | $\mathrm{ch}=3$ (`degen`) | Type 1 (4) |
| $U_{13}(7x+1)$ | 13 | 22 | 4 | 4 (Class 1) | none | 3 | 3 | $\mathrm{ch}=3$ (`AT`: $d=-1$) | Type 1 (5) |
| $U_{17}(5x+1)$ | 17 | 30 | 4 | 4 (Class 1) | none | 3 | 3 | $\mathrm{ch}=3$ (`AT`: $d=3$) | Type 1 (5) |
| $U_{19}(5x+1)$ | 19 | 34 | 4 | 4 (Class 1) | none | 3 | 3 | $\mathrm{ch}=3$ (`AT`: $d=18$) | Type 1 (5) |
| $U_{19}(7x+1)$ | 19 | 34 | 4 | 4 (Class 1) | none | 3 | 3 | $\mathrm{ch}=3$ (`AT`: $d=-2$) | Type 1 (5) |
| $U_{31}(3x+1)$ | 31 | 58 | 4 | 4 (Class 1) | none | 3 | 3 | $\mathrm{ch}\le 4$ (`degen`) | — |
| $\Lambda_5(\text{univ})$ | 16 | 65 | 15 | 15 (Class 1) | none | 6 | 6 | $\mathrm{ch}\le 7$ (`degen`) | Type 1 (16) |
| $U_4(3x+5)$ | 8 | 6 | 2 | 2 (Class 1) | none | 2 | 2 | $\mathrm{ch}=2$ (`AT`: $d=2$) | Type 2 (4) |
| $S_{24}(3x+5)$ | 24 | 17 | 3 | 3 (Class 1) | none | 3 | 2 | $\mathrm{ch}=3$ (`degen`) | — |
| $S_{24}(5x+1)$ | 24 | 14 | 2 | **3 (Class 2)** | `OVF(3,3)` | 3 | 2 | $\mathrm{ch}=3$ (`degen`) | — |

---

## 4. Real-Cycle Chromatic, Acyclic-Orientation & Fractional-Coloring Atlas

### Proved Theorems `[P]`

- **Theorem 4.1 (Outerplanarity, Fiorini Class-1 Collapse & Exact Stanley Law of $G_{\mathrm{vis}}(\mathbf{v})$) `[P]`:** Let $h_t = LB_t - St\in\mathbb{Z}$ ($B_t=\sum_{j<t}v_j$) be the exact integer-scaled excursion profile of any non-constant cyclic valuation vector $\mathbf{v}$ of length $L\ge 3$. Cyclic shifts translate $h_t$ by a constant, making $G_{\mathrm{vis}}(\mathbf{v})$ strictly rotation-invariant. No two visibility chords $(a,c)$ and $(b,d)$ ($a<b<c<d$) can cross (the interior endpoint would force contradictory strict inequalities $h_b<h_c<h_b$ or $h_b<h_a<h_b$). Hence $G_{\mathrm{vis}}(\mathbf{v})$ is a $2$-connected **outerplanar** graph with interior face lengths $f_1,\dots,f_r$ ($\sum(f_j-2)=L-2$):
  1. $\chi_{G_{\mathrm{vis}}}(t)=t(t-1)\prod_{j=1}^r \frac{(t-1)^{f_j-1}+(-1)^{f_j}}{t}$, giving exact Stanley count $a(G_{\mathrm{vis}})=2\prod_{j=1}^r(2^{f_j-1}-1)$.
  2. By Fiorini's theorem, every outerplanar graph with $\Delta\ge 3$ is **Vizing Class 1**; since every non-constant $\mathbf{v}$ has at least one chord, $G_{\mathrm{vis}}(\mathbf{v})$ has **0% Vizing Class-2 rate** and $\chi(G_{\mathrm{vis}})\le 3$ unconditionally.
- **Theorem 4.2 (Structure of $G_{\mathrm{jump}}(\mathbf{v})$ & $d<0$ Stratum-B Inclusion) `[P]`:**
  1. For $L\ge 6$, $G_{\mathrm{jump}}(\mathbf{v})\subseteq C_L^2$ is $K_4$-free, so $\omega(G_{\mathrm{jump}})\in\{2,3\}$ and $\chi(G_{\mathrm{jump}})\in\{2,3,4\}$. Exact $\chi_{G_{\mathrm{jump}}}(t)$ at any $t\in\mathbb{Z}$ (including Stanley $t=-1$ and $t=3,4$) is computable in $O(15L)$ time via the $B_4=15$-state Fortuin–Kasteleyn frontier transfer matrix, and exact $\chi_f(G_{\mathrm{jump}})$ via $O(L)$ DP-priced column generation.
  2. For every positive cycle of $3x+d$ with $d<0$, $T_{3,d}(x_{\min})\ge x_{\min}\implies 3x_{\min}-|d|\ge 2x_{\min}\implies x_{\min}\ge |d|$, so **Stratum A $\cap \{d<0\}$ is empty**.

### Stratified Atlas vs Matched Random Bridges `[C]`

Scanning $3x+d$ for all odd $|d|\le 199$ ($3\nmid d$, starts $\le 2.5\times 10^5$) yields **$N=207$ primitive real cycles** with $L\ge 5$ ($\max L=80$; Stratum A: $92$, Stratum B: $115$; $d>0$: $131$, $d<0$: $76$). For $q\in\{5,7\}$, $d=+1$ (starts $\le 5\times 10^5$), $5x+1$ yields two $L=3$ primitive cycles ($x_{\min}=13, \mathbf{v}=(1,1,5)$ and $x_{\min}=17, \mathbf{v}=(1,3,3)$, both $K_3$) and $7x+1$ yields zero cycles of $L\ge 3$. All $621$ cyclic rotation checks passed with exact integer diff `0` and max float diff $3.33\times 10^{-16}$; $30$ independent Deletion–Contraction cross-checks ($L\le 10$) matched both the FK transfer matrix and Theorem 4.1 to `0` error.

- **$G_{\mathrm{vis}}(\mathbf{v})$ Census ($207$ cycles):** $100\%$ outerplanar, $0/207$ Vizing Class 2, $207/207$ have $\omega=\chi_f=\chi=3$ ($0$ imperfect).
- **$G_{\mathrm{jump}}(\mathbf{v})$ Census ($207$ cycles):** $8/207$ ($3.9\%$) imperfect with $\chi_f>\omega$ (matching nulls: $3.9\%$ $\mathcal{G}$, $4.1\%$ $\mathcal{P}$; $\max \chi_f/\omega = 5/4$ on $C_5$ in $3x-179, x_{\min}=211$, and $7/6$ on $L=7$ cycles such as $3x-139, x_{\min}=2971$ and $3x+83, x_{\min}=157$); $5/207$ overfull Class 2 ($n_{\mathrm{chords}}\in\{0,L\}$ on odd $L$).

Representative individual real cycles spanning Stratum A/B and $d\gtrless 0$ `[C]`:

| Real Cycle | $x_{\min}$ | $L$ | $S$ | Strat | $G_{\mathrm{vis}}$ Chords / Ties / $\frac{1}{L}\ln a$ | $G_{\mathrm{jump}}$ Chords / $(\omega,\chi_f,\chi)$ | $G_{\mathrm{jump}}$ $\frac{1}{L}\ln a$ / 3-Col |
|---|---:|---:|---:|---:|---|---|---|
| $3x-1$ | 17 | 7 | 11 | B | 4 / 0 / 0.8837 | 2 / $(3, 3.000, 3)$ | 0.8029 / YES |
| $3x-179$ | 211 | 5 | 6 | B | 2 / 0 / 0.7978 | 0 / $(2, 2.500, 3)$ | 0.6802 / YES (OVF $C_5$) |
| $3x-139$ | 2,971 | 7 | 11 | B | 4 / 0 / 0.8837 | 4 / $(3, 3.500, 4)$ | 0.9080 / NO |
| $3x+83$ | 157 | 7 | 12 | B | 4 / 0 / 0.8837 | 4 / $(3, 3.500, 4)$ | 0.9080 / NO |
| $3x+47$ | 5 | 7 | 18 | A | 4 / 0 / 0.8837 | 6 / $(3, 3.500, 4)$ | 1.0010 / NO |
| $3x-145$ | 241 | 32 | 48 | B | 18 / 7 / 0.9534 | 9 / $(3, 3.000, 3)$ | 0.8072 / YES |
| $3x-181$ | 5,677 | 43 | 68 | B | 40 / 0 / 1.0636 | 16 / $(3, 3.000, 3)$ | 0.8440 / YES |

Stratified comparison against $M=150$ exact uniform $\mathrm{Geom}(1/2)$ bridges $\mathcal{G}(L,S)$ and $M=150$ multiset permutations $\mathcal{P}(\mathbf{v})$ per cycle (`JmpA` $=\frac{1}{L}\ln|\chi_{G_{\mathrm{jump}}}(-1)|$, `C3ent` $=\frac{1}{L}\ln\chi_{G_{\mathrm{jump}}}(3)$ on $3$-colorable cycles, `C4ent` $=\frac{1}{L}\ln\chi_{G_{\mathrm{jump}}}(4)$, `VisA` $=\frac{1}{L}\ln|\chi_{G_{\mathrm{vis}}}(-1)|$):

| Stratum | $N$ | `JmpA` Real / $\mathcal{G}$ ($t$) / $\mathcal{P}$ ($t$) | `C3ent` Real / $\mathcal{G}$ ($t$) / $\mathcal{P}$ ($t$) | `C4ent` Real / $\mathcal{G}$ ($t$) / $\mathcal{P}$ ($t$) | $3$-Col Rate R / $\mathcal{G}$ / $\mathcal{P}$ | `VisA` Real / $\mathcal{G}$ ($t$) / $\mathcal{P}$ ($t$) |
|---|---:|---|---|---|---|---|
| **ALL ($3x+d$)** | 207 | 0.8551 / 0.8586 (-1.31) / 0.8569 (-1.02) | 0.4200 / 0.4131 (+1.12) / 0.4139 (+0.97) | 0.9266 / 0.9214 (+1.53) / 0.9233 (+1.63) | 96.6% / 95.5% / 95.7% | 0.9409 / 0.9398 (+1.26) / 0.9406 (+0.59) |
| **Stratum A ($<|d|$)** | 92 | 0.9012 / 0.9063 (-1.12) / 0.9044 (-1.15) | 0.3469 / 0.3401 (+0.84) / 0.3392 (+1.19) | 0.8749 / 0.8660 (+1.42) / 0.8682 (+1.91) | 94.6% / 91.4% / 92.1% | 0.9466 / 0.9437 (+1.69) / 0.9458 (+0.66) |
| **Stratum B ($\ge|d|$)** | 115 | 0.8183 / 0.8205 (-0.71) / 0.8189 (-0.29) | 0.4762 / 0.4715 (+0.74) / 0.4724 (+0.30) | 0.9680 / 0.9658 (+0.63) / 0.9673 (+0.27) | 98.3% / 98.8% / 98.6% | 0.9364 / 0.9367 (-0.42) / 0.9364 (+0.01) |
| **$d>0$** | 131 | 0.8804 / 0.8841 (-1.05) / 0.8814 (-0.46) | 0.3790 / 0.3726 (+0.87) / 0.3745 (+0.43) | 0.8982 / 0.8919 (+1.34) / 0.8947 (+1.28) | 95.4% / 93.7% / 93.9% | 0.9451 / 0.9428 (+1.90) / 0.9443 (+0.89) |
| **$d<0$ (= StrB)** | 76 | 0.8116 / 0.8147 (-0.79) / 0.8146 (-1.09) | 0.4882 / 0.4828 (+0.70) / 0.4807 (+0.97) | 0.9756 / 0.9724 (+0.75) / 0.9725 (+1.02) | 98.7% / 98.6% / 98.8% | 0.9337 / 0.9348 (-1.04) / 0.9341 (-0.75) |
| **StrB & $d>0$** | 39 | 0.8313 / 0.8318 (-0.10) / 0.8272 (+1.17) | 0.4527 / 0.4493 (+0.27) / 0.4561 (-1.13) | 0.9531 / 0.9531 (+0.01) / 0.9573 (-1.15) | 97.4% / 99.2% / 98.1% | 0.9415 / 0.9404 (+1.02) / 0.9408 (+0.83) |

### Refuted Hypotheses `[R]`

- **`[R1]` Pure $2$-adic or modular chromatic invariants separate $3x+1$ from cycle-bearing families:** Refuted by Theorems 1.2 and 1.3 ($\Lambda_k(q,d)\cong\Lambda_k(1,1)$; $U_p^{(3,1)}\cong U_p^{(3,-1)}\cong U_p^{(3,5)}$ for $p\neq 5$).
- **`[R2]` Chromatic roots of Collatz graphs approach Sokal's bound or violate Jackson's zero-free interval:** Refuted (`max|z|/(7.9639\Delta) \le 0.126` across all 69 graphs; all pseudoforest roots lie on $\{0\}\cup\{|t-1|=1\}$; $100\%$ satisfy Jackson and Huh).
- **`[R3]` Functional-graph squares or carry-conflict graphs exhibit global fractional-coloring obstructions:** Refuted by Theorem 2.1 ($0/15$ imperfect on $G^2(U_k)$, $0/15$ on $C_k$); all imperfect modular/lift graphs are $d$-invariant.
- **`[R4]` Vizing Class-2 overfull subgraphs or Alon–Tarsi list-coloring gaps obstruct Collatz dynamics:** Refuted by Theorems 3.1–3.3 ($0/207$ Class 2 on $G_{\mathrm{vis}}$, $27/28$ Class 1 on $U_p$, zero list-coloring gap on $100\%$ of functional graphs and all $U_p$ up to $p=19$).
- **`[R5]` Real cycles deviate from matched random bridges in acyclic-orientation density or coloring entropy:** Refuted across every stratum (Stratum-B $|t|\le 0.74$; StrB & $d>0$ $|t|\le 0.27$ vs $\mathcal{G}(L,S)$). Raw Stratum-A vs Stratum-B shifts are $100\%$ explained by the $(L,S)$ ratio.

---

## Verdict

**ELIMINATED (Clean Negative / Structural Barrier — 0 LOC Lean).** Continent `C394` (Test `421`: graph coloring, chromatic polynomials, Stanley acyclic orientations, fractional coloring, Vizing edge coloring, and Alon–Tarsi choosability) is **closed with exact structural proofs**. Every pure modular or $2$-adic graph coloring invariant is killed by exact algebraic symmetries (Lagarias–Bernstein $(q,d)$-isometry and affine $d$-invariance), every functional and cyclic-visibility graph collapses into low-complexity pseudoforest/outerplanar regimes, and every rotation-invariant coloring/Stanley statistic on the 207-cycle real atlas matches exact $(L,S)$-conditioned random bridges with zero surviving signal on Stratum B.

## Reproducibility

All computations are implemented in self-contained C11 (`inst1_chrom_poly.c`, `inst2_frac_chrom.c`, `inst3_edge_list.c`, `inst4_cycle_atlas.c`) orchestrated by `replay.sh`:
```bash
gcc -O2 -Wall -Wextra -Werror -std=c11 inst1_chrom_poly.c  -o inst1_chrom_poly  -lm
gcc -O2 -Wall -Wextra -Werror -std=c11 inst2_frac_chrom.c  -o inst2_frac_chrom  -lm
gcc -O2 -Wall -Wextra -Werror -std=c11 inst3_edge_list.c   -o inst3_edge_list   -lm
gcc -O2 -Wall -Wextra -Werror -std=c11 inst4_cycle_atlas.c -o inst4_cycle_atlas -lm
./replay.sh   # enforces ulimit -v 240000 and timeout 12s on every binary
```
Verified clean exit (`0`) in **4.955s** total wall time (`inst1_chrom_poly`: 2.086s; `inst2_frac_chrom`: 0.071s; `inst3_edge_list`: 0.039s; `inst4_cycle_atlas`: 2.747s).
