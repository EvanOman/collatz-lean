# Wave 133B Autopsy: Continent 197 (Matching, Reliability, Chromatic Symmetric, Tutte Polynomials & Minors) & Continent 198 (Finite-State / Polynomial-Time Lutz Dimension, Borel Normality & LZ Compressibility)

> **Target:** `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**.
> **Outcome (`Tests 224–225`):** **FAST-KILLED AT GATE 0** as global proof engines for `Collatz.Conjecture` (`0` LOC Lean). **Stage-1 Permanent-Theory Candidate Dossier #65 banked** with full executable verification (`PASS`, `6.87 s`, `74,284 KiB` peak RAM under `ulimit -v 240000 && timeout 12s`).

---

## 1. Gate 0 Kill (Both Proposed Global Engines)

Both proposed engines fail Gate 0 against the full control suite (`3+`, `3-`, `3d5`, `5+`, `CF1/CF13/CF31/CF35`, finite two-edit cycles, high swap above `2^{71}`, and `O(1 + \log X)` sparse escape):

- **Graph-Polynomial / Matching-Pressure Engine (`Continent 197`, `Test 224`, `[P][C]`):**
  - Adding or removing an edge changes the matching sum `Z_G(z)` by at most a factor `1 + z` (`z > 0`), so editing `r` edges alters normalized log-pressure by at most `r\log(1+z)/N`. A sparse `O(\log N)` escape or `O(1)` high-swap cycle changes pressure by `o(1)`, and the undirected path backbone admits illegal branch transitions.
  - Over `\mathbb{F}_p`, scaling by `d'/d` conjugates unit-offset modular graphs `S_p`, identifying all unmarked polynomial/minor invariants across `3+`, `3-`, and `3d5` (for `p \ne 5`).
- **Resource-Bounded Dimension / Compression Engine (`Continent 198`, `Test 225`, `[P][C]`):**
  - Every fixed positive natural start has polynomial-time computable parity prefixes (linear bit growth), hence strong polynomial-time dimension `\operatorname{Dim}_{\mathrm{P}} = 0`; any periodic cycle or all-ones witness even has finite-state dimension `0`.
  - Full-measure normality theorems on `\mathbb{Z}_2` cannot exclude a measure-zero set of integer starts, and every constant-offset and carry-free control shares the exact same prefix-tree parity bijection `\Phi`.

---

## 2. Stage-1 Banked Permanent Theory (Candidate Dossier #65)

### Continent 197 — Matching Spectra, Reliability Windows, Stanley `X_G`, Tutte Polynomials, & Excluded Minors (`Test 224`, `[P][C][R]`)

1. **Matching Measures, Exact First Pressure Separations, & Spectral Edge (`§197.1`):**
   - Proves exact matching number `\nu = \lfloor n/2 \rfloor` across all path fusions and modular graphs `S_p`, proves a uniform path-cover root-multiplicity / discriminant continuity bound showing all limiting matching root measures `\xi` are **atomless**, and certifies the **first exact thermodynamic matching-pressure separations**:
     $$f_{3d5}(z) - f_{3+}(z) = -\frac{z^6}{9} + O(z^7) \quad (M_{12}(3d5) - M_{12}(3+) = 4/3), \qquad f_{S,3}(z) - f_{S,5}(z) = z^{10} + O(z^{11})$$
     (formal affine path trees of `S_p` coincide through depth `9` and first diverge `78,712` vs. `78,732` at depth `10`).
   - Proves `x_{\max} \to R = \sup\operatorname{supp}\xi < 2\sqrt{D-1}` uniformly (with `O((\log n)^{-2})` finite-size error for integer fusions and `S_p`, and a **unique** extreme root limit even for `CF1`), while proving `CF1` phase pressures `F_a(z)` oscillate (`F_1 > F_{3/2}` at both small `z` and large `z`, via a real-stable degree-`3` capacity lower bound `(4/(3\sqrt[3]2))^m`).

2. **All-Terminal Reliability Windows, Two-Terminal Separation, & Complex Zero-Free Disks (`§§197.2–197.3`):**
   - Proves exact uniform all-terminal reliability scaling (`r = 1 - u`):
     $$R(1-u) = \begin{cases} \exp(-Nu^2/4) + o(1) & D_N^+,\\ \exp(-Nu^2/9) + o(1) & G_N^+\ (3+, 3-, 3d5),\\ \exp(-Nu^2/5) + o(1) & G_N^+\ (5+),\\ \exp(-a_N u^2 - b_N u^3) + o(1) & G_N^+\ (\mathrm{CF1},\ \text{quadratic–cubic crossover at } s \asymp N^{2/3}),\\ \exp(-p u^4) + o(1) & S_p, \end{cases}$$
     contrasted with two-terminal reliability whose medians remain bounded strictly inside `(0, 1)` across all families.
   - Via a binary cycle-space cluster expansion, proves **order-independent complex all-terminal zero-free disks** **`|u| \le 1/1541`** (`D_N^+, G_N^+`) and **`|u| \le 1/16013`** (`S_p`), proves a positive fraction of all-terminal zeros are nonreal, and proves **every** `G_N^+` (`N \ge 4`) and **every** admissible `S_p` has an exterior two-terminal zero `|1 - r| > 1`.
   - Certifies complete order-`11` / `p = 11` matching, adjacency, chromatic, Tutte (`T(1,1), T(2,1), T(1,2), T(2,0), T(0,2)`), reliability, Merino–Welsh (on loopless bridgeless instances), Adiprasito–Huh–Katz log-concavity, and Schur-Cohn disk-count tables.

3. **Chromatic Numbers, Stanley Chromatic Symmetric Functions `X_G`, & Exact Minors (`§§197.4–197.5`):**
   - Proves an explicit **`2`-automatic `3`-coloring of EVERY `CF1` prefix** (`I = \{1\} \cup \{x>1 \text{ odd}: v_2(x-1) \text{ odd}\}` independent of density `1/3`, complement a tree!), completing **`\chi = 1 + \mathbf{1}_{N\ge 2} + \mathbf{1}_{N\ge b}`** (`b = 3` for `5+`, `b = 4` for all others), plus an `\exp(O_q(p/\log p))` exact `\chi_J(k)` partition algorithm and certified `3`-colorings of simple modular shadows through `p \le 1009`.
   - Certifies exact first claws (`7, 9, 8, 5, 6, 8`), first negative `e`-coefficients of `X_G` (`9, 9, 11, 5, 8, 10`), and first negative Schur `s`-coefficients (`9, 12, 25, 14, 15`; `CF1` is `s`-positive through `30` with a negative 3-row witness at `39`, bounding unrestricted first failure to `[31, 39]`).
   - Certifies **EXACT first `K_4`-minor thresholds (`10, 8, 8, 8, 8, 7`)** and **EXACT first nonplanarity (`K_{3,3}`-minor) thresholds**:
     $$3+: 14,\quad 3-: 12,\quad 3d5: 22,\quad 5+: 14,\quad \mathrm{CF1}: 12 \quad (D^+\ \text{planar for all } N),$$
     with both explicit minor branch-set models AND exhaustive plane-face + suppressed-core exclusions at `N - 1`; and proves the **Linkage Theorem**: every augmented family `G_N^+` and `S_p` eventually contains `K_{h,h}` (hence **every fixed finite graph**) as a minor!

---

### Continent 198 — Finite-State & Polynomial-Time Lutz Dimension, Borel Normality of Parity Constants, & LZ76/LZ78 Rates (`Test 225`, `[P][C][R]`)

1. **Exact Complexity-Bounded Gale Isometry vs. Maximal `0 \leftrightarrow 1` Finite-State Dimension Jumps (`§§198.1–198.4`):**
   - Proves `\Phi` and `\Psi` are **exact isometries** for `\dim_{\mathrm{P}}, \operatorname{Dim}_{\mathrm{P}}, \dim_{\mathrm{PSPACE}}, \operatorname{Dim}_{\mathrm{PSPACE}}`, and constructive Hausdorff/packing dimensions on **every** subset of `\mathbb{Z}_2` (exact capital-preserving prefix-tree gale pullback).
   - In sharp contrast, proves **maximal `0 \to 1` and `1 \to 0` finite-state dimension jumps occur in BOTH directions for ALL FIVE rules**:
     - Constructs ONE computable density-`0` integer address `x = \sum 2^{n_i}` (even with gaps tending to `\infty`) whose parity image `\Phi(x)` is simultaneously **base-`2` Borel normal (`\dim_{\mathrm{FS}} = 1`) under all four integer rules** (and proves a.s. normality for any fixed Bernoulli-`\beta` input `0 < \beta < 1`);
     - Constructs for `CF1` a computable `\operatorname{Dim}_{\mathrm{FS}}(x) = 0` address (approximable in upper Hamming density by eventually periodic rows, period `M = 3^{6v}`) with `\Phi_{\mathrm{CF1}}(x)` normal (contrasting the elementary `n_{i+1}/n_i > 2` sparsity obstruction);
     - Constructs for every `\theta \in [0, 1]` ONE zero-transition-density parity stream `w` (forbidding `00, 010` at `\theta = 1`) whose inverse address `\Psi(w)` is simultaneously **Borel normal under all five rules**.

2. **Complete Exact Dimension Table (`§198.5`):**
   - Computes exact general/effective/`\mathrm{P}`/`\mathrm{PSPACE}` vs. finite-state **set** dimensions across all five rules: `\mathbb{N}` (`0` vs. `0`), `\operatorname{Per}(T)` (**`0` vs. `1`**, despite every singleton having FS dim `0`), `E_\theta^w, S_\theta^w` (`h(\theta), h_+(\theta)` on both), their address preimages `E_\theta, S_\theta` (`h(\theta), h_+(\theta)` vs. **`1`**!), and Dossier #27's drawdown subshift `X_M` (`h_M` vs. **`\dim_{\mathrm{FS}}(\Psi X_M) = \mathbf{1}_{M \ge 1}`**).

3. **Borel Normality vs. Provable Non-Normality of Canonical Collatz Parity Constants (`§198.6`):**
   - **Horizon constant `\alpha_{\mathrm{hor}} = W_1 W_2 \cdots`:** unconditionally base-`2` Borel normal (`\dim_{\mathrm{FS}} = 1`) with exact `L_{78}^- = L_{78}^+ = 1` (it is its own LZ78 parsing!) and bounded-length non-repetition theorem proving `1/L \le L_{76}^- \le L_{76}^+ \le 1` (`L = 4` for `q = 3, \mathrm{CF1}`; `L = 6` for `5+`), while `W_1^{2^3} W_2^{2^6} \cdots` has `\dim_{\mathrm{FS}} = 1` yet `L_{76}^+ = L_{78}^+ = 0`.
   - **First-descent constant `\alpha_\sigma`:** **unconditionally NON-NORMAL across ALL FIVE rules!** For tripling (`3+, 3-, 3d5`), even without a first-moment assumption, blocked `10|1` crossings yield exact `g(101) = g(000) = 1/8 - r/(2m) \in (0.081412589, 0.081412590)` (`m \approx 3.492651852`, `r \approx 0.304471299`), forcing `\liminf [4(f_1 - 1/2) + 1/8 - f_{101}] > 0` and `\operatorname{Dim}_{\mathrm{FS}}(\alpha_\sigma) \le (1 - m/a^*) H_2(c)` (and `= 0` for capped `\sigma`, as well as for `CF1` first-drop, whose `f_{11}` oscillates!).
   - **Total-time constant:** unconditionally normal for `CF1` (without truncation!) and for tripling capped at `\lfloor C\log_2 n \rfloor` (`C \le 1/\mu`); for untrimmed tripling on any positive-lower-density convergent set `B`, normality `\iff f_1 \to 1/2 \iff \sum_{B_N} \tau(n) / (|B_N|\log_2 N) \to 1/\mu`.

4. **Direct Polynomial-Time Normal Addresses with Zero LZ Rates (`§§198.7–198.8`):**
   - Gives explicit polynomial-time constructions (`n_{k+1} = n_k + 25^k` for integers; `K = 2^{j^2}` clusters for `CF1`) achieving `\dim_{\mathrm{FS}}(\Psi(w)) = 1` with **both** upper Lempel–Ziv rates `L_{76}^+ = L_{78}^+ = 0` and `\operatorname{Dim}_{\mathrm{P}} = 0`, proves the self-contained two-sided chain `\dim_{\mathrm{P}} \le L_i^- \le \dim_{\mathrm{FS}}` (and upper analog), and certifies the full LZ76/LZ78 & gale replay census across all five rules and Sparse Test 28b.

---

## 3. Audit & Epistemic Summary

- **Verification:** C11 (`-O3 -Wall -Wextra -Wpedantic -Werror`) + exact-integer/Fraction Python suite verified byte-for-byte across all `40` manifest entries and `10` transcripts (`PASS`) in `6.87 s` (`74,284 KiB` peak RSS) under `(ulimit -v 240000 && timeout 12s ...)`.
- **Lean Budget:** `0` LOC Lean (strict adherence to [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)).
- **Next Target:** Candidate Dossier #65 queued for cross-model Stage-2 refereeing; both graph-polynomial and resource-dimension proof engines permanently retired (`Tests 224–225`).
