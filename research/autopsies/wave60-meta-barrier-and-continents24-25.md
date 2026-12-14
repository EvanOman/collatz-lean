# Wave 60 Autopsy & 60-Wave Synthesis — Continents 24–25 Kills (`Lemma 24`, `Theorem 25A`) & The Control-Uniformity Meta-Barrier (`Theorem M`, `F0–F6`)

> **Epistemic Status:** **Continents 24 & 25 `KILLED` (`Test 53`); `CSR` Theorems `1–6c` `STAGE-2 CERTIFIED` (upgraded to `β < 1/2` / `β < 1` & effective `j(L) = ⌊c_0 log₂ log₂ L⌋`); Control-Uniformity Meta-Barrier `Theorem M` (`F0–F6`) & Historical Escape Map formalized** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 53** in [`docs/STATUS.md`](../../docs/STATUS.md).
> **Companion Executable Gauntlet:** [`scripts/gauntlet_wave60_terras_iter_and_lorentzian.py`](../../scripts/gauntlet_wave60_terras_iter_and_lorentzian.py) & [`research/experiments/wave60-terras-iter-and-lorentzian.md`](../experiments/wave60-terras-iter-and-lorentzian.md) (`2.72s`).

---

## 1. Continents 24 & 25 Fast-Kill Summary (**Test 53**)

### 1.1 Continent 24 — `SL_2(ℤ)`, Gauss–Kuzmin–Wirsing, Quantum Modular Forms: **`KILLED`**
The word $A$ enters $\mathrm{GL}_2$ solely as the Borel matrix $M_A = \begin{pmatrix} 3^K & Q(A) \\ 0 & 2^S \end{pmatrix}$ with fixed point $x_A = Q/D$. **Lemma 24 (Borel Collapse, `[P]`):** with $N = \{\begin{pmatrix} 1 & n \\ 0 & 1 \end{pmatrix}\}$, double cosets $N M_A N$ remember only $(S, K)$ (`|D|`-symmetric), $N M_A$ gives $Q \bmod 2^S$ (`F1`), $M_A N$ gives $Q \bmod 3^K$ (`F1`), $N$-conjugacy gives $Q \bmod D$ (`C4`), $\mathrm{GL}_2(\mathbb{Q})$-conjugacy remembers only $(S, K)$, and $M_A$ is $\mathrm{GL}_2(\mathbb{Z})$-diagonalizable iff $D \mid Q(A)$ (Rosetta equivalence). Every modular/mock/quantum modular form, period polynomial, Eichler cocycle, GKW transfer operator, and Lewis–Zagier equation factors through one of those five rows.

### 1.2 Continent 25 — Lorentzian Polynomials & Matroid Hodge Theory: **`Theorem 25A` (Small Permanent Fact) + `KILLED`**
- **Theorem 25A (`[P][C]`):** $E_1(L)$ is **identically** the family of spanning sets of the **Schubert matroid $M_{K^*}(L)$** (bases = $K^*$-subsets $\{i_0 < \dots < i_{K^*-1}\} \subset [0, L)$ with $i_j \le \lfloor j \lambda \rfloor$), so $|E_K(L)| = I_{L-K}(M^*)$ is unconditionally ultra-log-concave (`ULC(L)`) and Lorentzian (also proved algebraically in 3 lines in Wave 60 Track 2).
- **Kill (`[P][C]`):** The matroid depends only on word support — identical for $3n - 1$, $5n + 1$, and all bounded-offset systems (`C1, C3` fail), strictly a $p = 1$ object, never real-rooted for $L \ge 7$ (exact Sturm sequences `L = 1..32`), and $G_{K,S,p}(z) = \sum_A z^{Q(A) \bmod p}$ fails log-concavity under every cyclic shift (`0 / 9`) while its zero-fiber fails M-convexity at `(6, 10, 7)`.

---

## 2. Continent 26 — The 60-Wave Control-Uniformity Meta-Barrier (`Theorem M`, `F0–F6`)

**Theorem M (Control-Uniformity / Relativization Barrier, `[P]`):** Let $\mathcal{C}$ be a family of dynamical systems containing Collatz, $\Pi$ a property, and $\mathrm{Th}(\mathcal{C})$ the statements true in every member of $\mathcal{C}$. If some $\mathfrak{S}' \in \mathcal{C}$ satisfies $\neg \Pi(\mathfrak{S}')$, then no derivation of $\Pi(\text{Collatz})$ uses only premises in $\mathrm{Th}(\mathcal{C})$. *(Note: this is a soundness / relativization-type barrier, not a Razborov–Rudich hardness barrier, and holds class-by-class and on the two joint blocks `F2 ∪ F3 ∪ F4` [finite-edit witnesses] and `F1 ∪ F5a ∪ F6` [all-$K$, `(T, ℤ_{<0})`].)*

| Class | Definition (obstruction step lies in…) | Witness: all-$K$ cycles | Witness: $K \ge K_0$ cycles | Witness: divergence |
|---|---|---|---|---|
| **`F0`** | Uniform over periodically-linear maps (`[R]`) | Conway / Kurtz–Simon (`Π^0_2`-complete) | Same | Same |
| **`F1`** | Closed condition on $\prod_{\ell \in P} \mathbb{Z}_\ell$ holding on $\mathbb{Z}_{>0}$ | Density of $\mathbb{Z}_{>0}$ in $\widehat{\mathbb{Z}}$ hits $-1, -5, -17$ | Finite $P$: $(S, K) \equiv (1, 0) \pmod{\mathrm{lcm}(p-1)}$ (`P = all primes`: no witness, only `C4`) | Every parity word occurs in $\mathbb{Z}_2$ |
| **`F2`** | Strict inequality continuous under finite/sparse edits | 2-point edit $d(5)=d(11)=7$: $5 \leftrightarrow 11$ | Planted cycles (`F3`) | Planted sparse ray (`F3`) |
| **`F3`** | Valid for every bounded offset $d(x) \in \{1, 7, \dots, 43\}$ | $3n + 7$ cycle `{5, 11}` | **100% PROVED `[P]` for ALL `K ≥ 2`** (mod-3 disjoint ascent/descent + 27-connector proof, replayed `499/499` on `K = 2..500`; `e ≤ 4` for `K = 2..40`, [`wave61-f3-kummer-cdt.md`](../experiments/wave61-f3-kummer-cdt.md)) | $3x + d \equiv 2 \pmod 4$ sparse escaping ray ($x \mapsto > 1.5 x$) |
| **`F4`** | Statistical bound "all but $\rho$-fraction", $\rho \ge 2^{-0.95 L}$ | $K$ words fit inside $2^{-0.95 S}$ | Same | Single orbit has density `0` |
| **`F5a`** | Identity valid for every rational cycle $x_A = Q/D$ | All $2^S$ words have rational cycles | Same | N/A |
| **`F5b`** | Fixed rank $m$, constants $C(m) \to \infty$ | Empirical non-uniformity | Same | N/A |
| **`F6`** | Equivalence or functorial component count | $3n - 1$ has $\ge 3$ components; circular | Circular | Circular |
| **`F7`** | Sub-$\ell^2$ termwise Fourier/sieve/spectral detector (`Wave 65B`, `E4`) | Parseval forces $\mathrm{RMS}(|F(a)|) \ge \sqrt{C} \approx 2^{0.475 S}$ (`r(0)=0` missed by `≥ 2^{0.475 S}`) | Same | N/A |
| **`F8`** | Entropy–capacity / injective-transport proxy (`Wave 70`, `Theorem D`) | N/A | N/A | Positive-drift maps (`log_2 q > 2`, e.g. `5n+1`) have singular `q`-adic law (dim `2/log_2 q < 1`), forcing `TV ≥ 1 - X^{-c}` vs any uniform proxy |

**Rational-Cycle Principle (`[P]`):** Cycles of $3n + d$ ($\gcd(x, d) = 1$) are exact Collatz cycles in $(1/d)\mathbb{Z}$. Hence any proof must use integrality at primes outside $\{2, 3\}$ **jointly**, not one prime at a time (`F1`).

---

## 3. Historical Escape Map & The Sole Unexplored Shape (`Continent 27`)

Auditing 12 landmark theorems against `F0–F6` (`Wiles/FLT`, `Faltings/Vojta/Subspace`, `Mihăilescu`, `Furstenberg/EKL`, `Ratner/Margulis`, `Green–Tao/Zhang–Maynard`, `Tao 2019/Koukoulopoulos–Maynard`, `Pila–Zannier`, `Cap set/Dvir`, `Dimitrov / Calegari–Dimitrov–Tang`, and `Four-Color / YAH`) isolates **ONE genuinely unexplored modern mathematical shape** outside `F0–F6` (since weighted-automaton/matrix certificates were already killed through `6.97B` tuples in Wave 51 `Test 41`):

- **Continent 27 Candidate (Wave 61 Target) — `Dimitrov` / `Calegari–Dimitrov–Tang` Arithmetic Capacity, Holonomy Bounds, & Unbounded-Rank Height Gaps on `ℤ[2^{1/K}]` / `ℤ[3^{1/S}]`:** Global, exact, unbounded-degree height gap matching the Rational-Cycle Principle — currently open for lack of a power-series or algebraic-number encoder whose integrality captures $D \mid Q(A)$ uniformly in $K$.
