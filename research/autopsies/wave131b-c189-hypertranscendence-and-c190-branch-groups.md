# Wave 131B Autopsy — Continent 189 (Hypertranscendence, Mixed-Jet Independence, & Mahler/Difference Galois Theory) & Continent 190 (Exact `J_n` Orders `\dim_H = 2/3`, Discrete Weak Branching, Torsion-Free `H`, & Non-Expanding Amenable Schreier Geometry)

> **Status:** `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**. Both proposed global engines fail Gate 0 (**0 LOC Lean**, fast-kill per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)), while producing substantial permanent-theory results (Candidate Dossier #61, queued for cross-model Stage-2 refereeing).

**Reading key:** `[P]` = paper proof, `[C]` = bounded exact computation, `[R: source]` = imported result, `[H]` = open question or unproved hypothesis.

---

## 1. Gate 0 Kill & Adversarial Control Gauntlet (`Tests 216–217`)

1. **Continent 189 (`Test 216` — Differential-Algebraic / Mahler Rigidity of Basin & Inverse-Tree Series):**
   - **Kill (`[P][C]`):** An omitted doubling ray `\{2^j x\}` already obeys a 2-term inhomogeneous Mahler equation, and periodic holes (e.g. `3\mathbb{N}`) are rational. All new Terras hypertranscendence and marked inverse-tree jet-independence theorems hold verbatim on cycling controls (`3x-1, 3x+5, 5x+1`), and specializing a transcendental mark `t` or `v` to `1` can collapse all differential-independence information.
2. **Continent 190 (`Test 217` — Automaton-Group Transitivity & Schreier-Graph Expansion):**
   - **Kill (`[P][C]`):** Translation `T(x) = x + 1` and itinerary re-encoding `F` do not implement forward iteration `L`; `T` alone makes every finite level transitive even on cycling maps; the high swap (`h = (4^{52}-1)/3 > 2^{71}`) changes `0/4096` rows at depth `12`; and uniform expansion of the transitive towers `\Gamma_t(H_0), \Gamma_t(J_0)` is **explicitly disproved** below.

---

## 2. Permanent Theory Banked (Candidate Dossier #61)

### Part I — Continent 189: Hypertranscendence, Mahler Obstructions, & Difference Galois Theory

- **Unconditional Hypertranscendence of Every Irrational-Slope Terras Series (`§189.1`, `[P][C]`):**
  - Proves `T_a(z) = \sum_{n \ge 1} c_n z^n` is **hypertranscendental over `\mathcal{M}_R`** (germs meromorphic past the radius of convergence `R = a^a(1-a)^{1-a}`) for **every irrational `0 < a < 1`** (including `T_3, T_5`), via a two-variable annular rescaling limit `(T2)` and independent quadratic-sign automorphisms isolating the top degree (with zero "natural boundary implies hypertranscendence" fallacy).
  - **Joint Differential Independence of All Mahler Iterates (`[P]`):** Proves **every** collection of dilates `T(z^n)` with pairwise distinct radii — in particular BOTH families `\{T_3(z^{k^i}), T_5(z^{k^i})\}_{i \ge 0}` for any integer base `k \ge 2` — is **jointly differentially algebraically independent over `\mathbb{C}(z)`** (simultaneously ruling out nonlinear ADEs, Mahler equations, and `k`-regularity in every base!). Extends to **every nonzero complex odd mark `y \ne 0`**, including the critical tilt `y = a/b`.
- **Mixed-Jet Independence of Marked & Spatial Inverse Trees (`§§189.2, 189.4`, `[P][C]`):**
  - Via a nonlinear **Linearization Lemma** exploiting unboundedly many fresh prime-power cyclotomic poles, proves ALL mixed Euler jets `D_z^a D_v^b U_y(z, v)` are algebraically independent over `\mathbb{C}(z, v)` (hypertranscendental at every transcendental `v_0`; meagre exceptional set on formal units at `v = 1`, while `y = 1, v = 1` remains `[H]`).
  - Derives the exact mixed `(2, q)` dilation equation for the spatial level series `H(z, t) = \sum t^n \sum_{L^n x = 1} z^x` (with explicit `-t z^{-3}[z^1]H(z, t)` correction for `3d5`), proving joint algebraic independence of all mixed derivatives and dilations (and non-Mahler in every base for `CF1` spatial series).
- **All-Base Non-Mahler Theorem for Unmarked `B_3(z), B_5(z)` (`§189.3`, `[P][R: Dossier #19, Adamczewski–Bell–Smertnig Prop. 6.4]`):**
  - All four positive integer level series (`3+, 3-, 3d5, 5+`) have integer nonnegative coefficients and exact radius `q/(q+1)` whose reciprocal `1 + 1/q` is rational non-integral, ruling out **every** Mahler base `k \ge 2` via Adamczewski–Bell–Smertnig's height-gap theorem.
- **Exact Difference Galois Group, `W_{\mathrm{CF1}}` Obstruction, & `51` Rank Certificates (`§§189.5–189.7`, `[P][C]`):**
  - Rules out any finite-rank `(\sigma_2, \sigma_q)` Picard–Vessiot system for `H(z, t)`, while proving the even-projection subseries `E_{a_1}, \dots, E_{a_r}` (`E_a = \sum z^{a 2^n}`) are jointly hypertranscendental with exact Picard–Vessiot difference Galois group **`\mathbb{G}_a^r`**.
  - Proves all five flip-weight series `W` and unmarked `B_{\mathrm{CF1}}` are non-regular in every base, and proves **`W_{\mathrm{CF1}}` is non-Mahler in EVERY base not a power of `2`** (using exact `2`-adic reduction degree `2^{m+1}-2` mod `2^m`). Certifies **`51` full-rank mod-`65521` jet/Padé/Mahler/kernel matrices** (`rank.c`, up to `D = 420`).

### Part II — Continent 190: Exact `J_n` Orders (`\dim_H = 2/3`), Weak Branching, Torsion-Free `H`, & Schreier Geometry

- **Exact Section Monoids & Non-Contracting Activity (`§190.1`, `[P][C]`):**
  - Classifies all depth-`t` and all-depth normalized sections (`1 \le c < q^k, q \nmid c` for `3\pm 1, 5+`; exact overshoot for `3d5`; all degree-`< k` `c(1)=1` by depth `2k-1` for `CF1`), proves every section of `F` is nonidentity (activity `2^t`), and proves no self-similar group containing `F` is contracting.
- **EXACT All-Depth Order Formula `\dim_H(J) = \dim_H(H) = 2/3` (`§190.2, §190.5`, `[P]`):**
  - Constructing two independent Laurent-polynomial lamp coordinates `(m, t)` with exact section equations `(S)` yields exact quotients `J_n/[P_n, N_n]N_n^2 \simeq (R_{r_n} \oplus R_{s_n}) \rtimes C_{l_n}` (`r_n = \lfloor n/2 \rfloor, s_n = \lceil n/2 \rceil, l_n = 2^{\lceil\log_2 s_n\rceil}`) and the **exact closed order formula for ALL depths `n \ge 1`**:
    $$\log_2 |J_n| = \lfloor 2^{n+1}/3 \rfloor + r_n + \log_2 l_n.$$
  - This closes C162/C181's Hausdorff-dimension bracket `[156, 177]/256` to the **exact value `2/3`** (`\dim_H(J) = \dim_H(H) = 2/3`, **`\dim_H(G_5) = 1/3`**). Remarkably, the carry-free 3-generator envelope `L = \langle F_{\mathrm{CF1}}, T_{\mathrm{CF1}}, M_{\mathrm{CF1}} \rangle` has the **exact same order `|L_n| = |J_n|`** at every depth `n \ge 1` (and `\dim_H(C) = 2/3`)!
- **Discrete Weak Branching, Torsion-Free `H`, & Affine Rigidity (`§§190.2–190.3, §190.5`, `[P][C]`):**
  - **Explicit integer-exponent rigid stabilizers:** `[DT^{2^s}D^{-1}, T^{2^s}] = i^s([DT^{3^s}D^{-1}, T]) \in H_0` proves BOTH discrete `H_0, J_0` and their closures `H, J` are **weakly branch** (yet NOT branch, regular branch, or just-infinite because the global shift degree `c: J_0 \to \mathbb{Z}` kills every non-root rigid stabilizer; `G_{5,0}, G_{-1,0}` have trivial proper rigid stabilizers).
  - **Exact Torsion Dichotomy (`[P]`):** Every involution of `J` satisfies `t = 0` or `t + m = 0`, proving the entire subgroup `\{m = 0\}` — including **`H, H_0, N, G_5, G_{5,0}` — is 100% torsion-free**, while every nonidentity torsion element of `J` has order **exactly `2`** with countable Haar-null fixed set (`18,738` non-trivial words of length `\le 6` checked). In contrast, discrete carry-free `C = \langle F_{\mathrm{CF1}}, T_{\mathrm{CF1}} \rangle` contains an explicit rigid involution `Z` and embeds **EVERY finite `2`-group**!
  - **Affine Rigidity (`[P]`):** The entire affine subgroup of discrete `J_0` is `\langle T, M \rangle`: **neither `M_5` nor `U = -1` lies in discrete `J_0`** despite both lying in profinite closure `J`! Proves exponential word growth via explicit free positive semigroups (`F, TF`; `F, UF`; `F, VF`).
- **Linear Diameter, Non-Expansion, One-Ended Amenable Boundary Graphs, & Exact Spectra (`§§190.4–190.7`, `[P][C]`):**
  - Via quantitative balanced-coalescence Haar transport `(G)/(G2)`, proves the transitive finite Schreier towers `\Gamma_t(H_0), \Gamma_t(J_0), \Gamma_t(C)` have **linear diameter `\Theta(t)`** and **do NOT expand** (`h_t \ll 1/\log t` for integers; `c/t \le h_t \ll \log\log t / \log t` for `CF1`), while **every** boundary orbital graph of `H_0, J_0, C` is **amenable, transient, and one-ended**!
  - Proves exact all-depth simple girths for all 5 finite towers and separates the marked boundary orbit girth (`4, 3` for `H_0, J_0`) from the Haar-typical boundary orbit girth (`6, 5`).
  - Certifies two-sided Chebyshev spectral-gap enclosures and **exact algebraic adjacency spectra** (`117` monic integer polynomial factors in `spectra.bin`) through depth `12` (`N = 4,096`) for all five groups (`G_5` has exact component count `2t`).

---

## 3. Reproducibility & Verification Summary

- Verified under `(ulimit -v 240000 && timeout 12s ...)` in **6.74 seconds** (`43,632 KiB` peak RSS) with zero repository/Lean modifications: frozen `Collatz/Statement.lean` SHA-256 verified, all `21/21` `SHA256SUMS` digests matched, and all `9/9` verifier suites (`gate, terras, poles, extra, decode, orders, rank, graph, spec`) passed byte-for-byte.
