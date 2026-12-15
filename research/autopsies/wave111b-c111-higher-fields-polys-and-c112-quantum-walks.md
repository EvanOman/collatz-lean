# Wave 111B: Higher-Degree Norm-`(2, 3)` Number Fields, Critical/Expanding Polynomial Collatz, & Quantum Transport / Spectral Localization on Collatz Trees and `G_p` (Continents 111–112)

> **Status:** Unformalized research manuscript (`[P]` proof, `[C]` exact integer/rational verification, `[R]` attributed external result, `[H]` open/unproven). `Collatz.Conjecture` (`Collatz/Statement.lean`, SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**. Queued as **Candidate Dossier #22** for independent Stage-2 adversarial refereeing.

---

## Executive Summary

Wave 111B extends the program into two completely untouched mathematical continents:

1. **Continent 111 (`Test 138`, Candidate Dossier #22 — Higher-Degree Norm-`(2, 3)` Number Fields & Critical/Expanding Polynomial Collatz):**
   - **Complete classification of all-place contracting-in-mean cubic & totally complex quartic fields (`[P][C]`):** Requiring `|\sigma(m)| < |\sigma(\pi)|^2` at every Archimedean place leaves finitely many pairs in every degree, **zero** totally real fields of degree `\ge 3` (`16(1-(3/4)^{2/n})^n < 1`), **exactly `9` cubic fields** (all `9` PIDs), and **exactly `49` totally complex quartic fields** (all `49` PIDs, even without assuming PID, via exact `2^{1800}`-scale enclosures and Minkowski/Frobenius ideal audits).
   - **Universal Rényi transfer `(1)` (`[P]`):** For any norm-`(2, 3)` ring of integers with ramification index `e = v_m(3)`, `\min\{b, (a-1)\log(3)/e\} \le \lim P_j/j \le \min\{b, (a-1)\log 3\}` — giving the exact unramified Rényi spectrum in **every** degree when `e = 1`.
   - **Higher-degree escape & `F11-NF` extension (`Theorem S` & `Theorem D`, `[P][C]`):**
     - *Theorem S (Disjoint Last-Gap Disks):* Proves actual height escape from `1` in `\mathbb{Z}[\sqrt[3]{2}]` for all unit twists `k \le -2`, AND constructs escaping orbits with the **full unramified local package** (`e = 1`, primitive orders `2\cdot 3^{j-1}`, full Rényi spectrum) in **every degree `n \ge 3`** (including a PID witness in degree `3` at `D_K = -244`), extending Meta-Barrier `F11-NF` to all degrees `n \ge 3` (while explicit finite cycles disprove cycle uniqueness even under all-place mean contraction).
     - *Theorem D (Actual Norm Growth Despite Negative Linear Drift):* In untwisted `\mathbb{Z}[\sqrt[3]{2}]` (`k = 0`), proves that on `X \le z^+ \le 2X, |z^c| \le 1` through `n = \lfloor (1-\delta)\log_2 X \rfloor`, both `n^{-1}\log((T^n z)^+/z^+)` and `n^{-1}\log(|N(T^n z)|/|N(z)|)` converge in probability to **`\frac{1}{2}\log(1 + 2^{1/3}) - \log 2^{1/3} > 0`**, directly contrasting the negative linear-cocycle norm rate `\frac{1}{2}\log(3/4) < 0` (and proves density-zero bounded-norm visits on every nonrepeating orbit).
   - **Sharp width transition & exact cycle counts in characteristic `p \ge 2` polynomials (`Theorem P`, `[P][C]`):**
     - *Critical binary (`m = t^2 + t + 1, \pi = t, d = 1`):* Proves `\min_{\rm cycle} \deg f \le 2^{v_2(K)} - 2` (`4 \mid 2K`), **unique** nonzero cycle of degree-width `\le 2` (period `4`), and **already at width `3`**, at least `(2^{M_k} - 1)/(2K)` primitive cycles of length `2K` for every `K = 2^k` (`k \ge 3`, `M_k = \lceil K/12 \rceil` odd `k`, `\lceil K/48 \rceil` even `k`).
     - *Expanding ternary (`m = 1 + t^2, \pi = t, d = 1`, `+\frac{1}{3}` drift):* **Every** balanced signed word of length `2\cdot 3^k` is realized (periodic polynomials dense in `\mathbb{F}_3[[t]]`; exact `3^{21}-1 = 10,460,353,202`-start census through step `54`), AND maximum initial expanding run from `\deg \le 3^k - 3` (`k \ge 2`) is **exact `3^k`** (via half-line adjacency Frobenius identity).
     - *Contracting ternary (`m = t + 1`):* Every orbit is eventually periodic with primitive period `3B` (`B = 3^k`), exact degree band `[2B, 3B - 1]`, and exact count `(2^{B/s} + 2\cdot 3^{B/s})^s`.
     - *Binary quadratic divisor (`\pi = t^2 + t + 1`, `m = t^3 + t + 1`):* Infinite primitive cycle family `(1+t)^{2^k - 2}` attaining the minimum-degree bound.

2. **Continent 112 (`Test 139`, Candidate Dossier #22 — Quantum Walks, Spectral Localization, & Non-Hermitian Pseudospectra on `\mathcal{T}_\pm` & `G_p`):**
   - **Exact convergent algebraic spectrum & norm of Collatz inverse trees (`Theorem T`, `[P][C]`):** Every full component of `3x \pm 1` (and each cut cycle tree's essential spectrum) shares one common spectrum `S_3 = -S_3 \supset [-2, 2]` given by convergent finite cone Gram functions `(3)–(4)` with explicit error `6\sin(\pi/(2(R+1)))`, with certified rational norm enclosures **`2.53 < \|A_3\| \le 2.54`** and **`2.50 < \|A_5\| \le 2.51`** (depth-`26` exact tree norm & Lanczos tables + infinite-tree Chebyshev `R(t), d_Q(t)` certificates for `t = 1..5`).
   - **Coexistence of infinite-dimensional localization, pure AC intervals, & ballistic transport (`[P]`):**
     - **Zero is an embedded eigenvalue of infinite multiplicity** on `\mathcal{T}_+`, `\mathcal{T}_-`, `\mathcal{T}_{+5}`, AND `\mathcal{T}_5` (zero finitely supported eigenvectors), giving root spectral atom `\ge 1/7` and **Cesàro mean root return probability `\ge 1/49`** on `\mathcal{T}_+`!
     - **Purely absolutely continuous spectrum** on open neighborhoods of **`\pm 1`** on `\mathcal{T}_+` and multiplier-`3` control trees (proved via explicit positive-definite quadratic forms `L_A, L_B` on mod-`9` `A/B/C` branch groups + Schur core compression `(z - D - r(z)P)^{-1}`).
     - **Exact ballistic velocity measure `(Q)`** on every attached bare doubling ray, proving **`d_Q(t) = \Theta(|t|)`** simultaneously with `\ge 1/49` return localization.
   - **Modular quantum walks `G_p` & non-Hermitian pseudospectra (`Theorem H`, `[P][C]`):**
     - Proves **both** symmetric spectral edge gaps of `G_p` are **`\Theta((\log p)^{-2})`** (`4 - \lambda_2 \asymp 4 + \lambda_p \asymp (\log p)^{-2}`).
     - Proves **spatial delocalization** of every eigenspace on a density-`1` set of sites (`p^{-1}\sum_x \max_\lambda (E_\lambda)_{xx} \to 0`) using Følner amenability of `\langle 2x, (3x+1)/2 \rangle \subset \mathrm{Aff}(\mathbb{Z}[1/6])`.
     - Certifies exact rational minimal polynomials, gaps, and spectral supports across **all `167` primes `5 \le p \le 1009`** (`144` simple full-support spectra, `23` double spectra, sole zero-projector-diagonal exception `p = 23` at `\pm 2`) + exact rational average mixing matrices `\overline{M} = a^t G^{-1} a` through `p = 31`.
     - Proves **finite-propagation `\Omega(\log p)` no-quadratic-speedup theorem** for localized starts under both CTQW `e^{-itA}` and Szegedy DTQW `W` (and exact monitored hitting `\Omega(p)`).
     - Proves exact closed-form semialgebraic pseudospectra `(5)`, exact origin threshold (`0` iff `\operatorname{ord}_p(3/4)` even — `113/167` primes — else `2\sin(\pi/(2\ell))`), exponentially accurate Hatano–Nelson bare-ray boundary pseudomodes throughout the ellipse `(\Re z/(r+r^{-1}))^2 + (\Im z/(r-r^{-1}))^2 < 1` (`Theorem H`), and `N/216 + O(1)` exact finite-interval compact zero modes.
   - **Control & Meta-Barrier Audit (`[P][C]`):** Modular relabeling `x \mapsto d' d^{-1} x` makes all unit-offset modular spectra and pseudospectra sign-blind (`F1`); Dossier #14's `C^*`-isomorphism makes full-graph `*-polynomial` spectra sign-blind; `O(\log N)` edits perturb Hermitian eigenvalue/singular-value counting functions by `O(\log N)` (`F2`/`F-LOC`); and a Test-129-style class-2 `O(\log X)`-edit ray preserves the entire rooted `1`-component and all its quantum dynamics identically while escaping (`F10`), **fast-killing** spectral/quantum-transport routes to cycle uniqueness or no-divergence.

---

## Elimination Filter & Open Gap Ledger

| Item | Verdict | Exact Status / Remaining Issue |
|---|---|---|
| Negative linear norm drift + unramified Rényi package `\implies` bounded orbits (`F11-NF`, degree `n \ge 3`) | **FAST-KILL `[P][C]`** | Refuted in every degree `n \ge 3` by Theorem S (PID witness at `D_K = -244`); all-place mean contraction still admits multiple nonzero cycles (`9` cubic, `49` quartic PIDs). |
| Positive polynomial digit drift `\implies` sparse cycles / no low-width cycles | **FAST-KILL `[P][C]`** | Width-`3` exponential primitive cycles in critical `\mathbb{F}_2[t]` (Theorem P); dense periodic points & exponential width-`1` cycles in expanding `\mathbb{F}_3[t]`. |
| Tree spectral radius / embedded zero modes / modular quantum walks as `3x \pm 1` or global Collatz separators | **FAST-KILL `[P][C]`** | `S_3`, `\|A_3\|`, infinite zero-mode multiplicity, pure AC near `\pm 1`, and modular spectra/pseudospectra transfer across `3x \pm 1` (`F1`) and identical-`1`-component escaping edits (`F10`/`F-LOC`). |
| Sublogarithmic quantum speedup on `G_p` from localized starts | **FAST-KILL `[P]`** | Excluded by finite propagation (`\Omega(\log p)` locality obstruction for both CTQW and Szegedy DTQW). |
| Permanent structure theorems (`9/49` classification, Thms S, D, P, T, Q, H, `167`-prime certs) | **SURVIVES as Candidate Dossier #22 `[P][C][R]`** | Queued for independent Stage-2 hostile refereeing before promotion. |
| Open gaps `[H]` | **`[H]`** | Escape of `1` in untwisted `\mathbb{Z}[\sqrt[3]{2}]` (`k = 0`), polynomial escape in critical `\mathbb{F}_2[t]`, bound states in `(2, \|A_3\|)` on `\mathcal{T}_+`, and single global limiting quantum velocity for the full tree. |
