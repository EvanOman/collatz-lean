# Wave 51 Autopsy — Wild Orthogonal Moonshots II (Continents 6–9) & Disproof Anatomy

> **Epistemic Status:** **`KILLED` across Continents 6–9 (`L4–L7`); 5/6 disproof mechanisms `KILLED`, leaving `M6` (`2`-adic regeneration conspiracy) for cheap Wave 52 Gate-0 Probe R** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 42** in [`docs/STATUS.md`](../../docs/STATUS.md).
> **Companion Wave 51 Continent-5 Kill:** [`research/experiments/wave51-matrix-certificate-gauntlet.md`](../experiments/wave51-matrix-certificate-gauntlet.md) (`Test 41`).

---

## 1. Verdict Summary

Four further completely untouched mathematical continents — (6) Stone–Čech compactification `(βℕ, +, ·)` & Ramsey ultrafilters, (7) algorithmic information theory & Kolmogorov complexity, (8A) global reciprocity / Brauer–Manin / Kummer towers / descent, (8B) non-standard models `*ℕ` / overspill / Loeb measure, and (9A) sum-product / Szemerédi–Trotter on the cycle set `3X + 1 ⊂ {2^a} · X` — were rigorously analyzed and **all killed via four new universal structural lemmas (`L4–L7`)**. On the disproof side (9B), five of six structural mechanisms for a hidden counterexample fail rigorously, leaving only `M6` (`2`-adic regeneration conspiracy) as a cheap, falsifiable Gate-0 seal (`Probe R`).

---

## 2. Four New Universal Kill Lemmas (`L4–L7`, `PROVED`)

1. **`L4` (Stone Tautology on `βℕ`):** Clopen subsets of $\beta\mathbb{N}$ are closures $\overline{A}$ with $\widetilde{C}^{-1}(\overline{A}) = \overline{C^{-1}(A)}$, so clopen $\widetilde{C}$-bi-invariant sets are closures of unions of components — another Rosetta restatement (Test 35). No nonprincipal ultrafilter reaches `1` because $C$ is finite-to-one.
2. **`L5` (`βℕ` Idempotent `d`-Blindness & `±`-Symmetry of Ideals):**
   - **`L5a`:** Every additive idempotent $p + p = p$ satisfies $m\mathbb{N} \in p$ for all $m \ge 1$ ($\pi_m(p) = 0$), so $p$ is even to all orders and $p \equiv 0 \pmod 3$: its grand orbit is $\{2^k p : k \in \mathbb{Z}\}$ and the odd branch is **never taken** for any $3n + d$ or $5n + 1$. `IP` and central sets live inside $\pi^{-1}(0)$.
   - **`L5b`:** Negation gives $(\mathbb{N}, +, 2n, 3n - 1) \cong (-\mathbb{N}, +, 2n, 3n + 1)$; piecewise syndeticity is preserved by $A \mapsto aA + b$ and $A \cap 2\mathbb{N} \mapsto A/2$, so $\overline{K(\beta\mathbb{N}, +)}$ is $\pm$-symmetric. Verified on $3n - 1$ ($n \le 2 \times 10^6$): all three basins (`1, 5, 17`, densities `0.327, 0.324, 0.349`) hit every residue mod `2..96`, contain Moreira triples `{x, x+y, xy}`, and show growing intervals and gaps.
3. **`L6` (Kolmogorov & Algorithmic-Randomness Kill):**
   - If a nontrivial cycle exists, a fixed short dovetailing program outputs its minimum, forcing $K(x_{\min}) = O(1)$ and $K(x_j) \le \log_2 K + O(1)$ (no lower bound $K(x) \to \infty$ can hold; by Chaitin, no fixed theory proves $K(x) > c$ for a specific $x$).
   - Computable Sparse Test 28b and $5n + 1$ have $K(F) = O(1)$ and escaping seeds with $K = O(1)$, killing pure $K$ and Levin $Kt$ arguments. Incompressibility is Terras under $K \leftrightarrow \log_2(\text{count})$; Martin-Löf / Schnorr randomness lives on a measure-1 subset of $\mathbb{Z}_2$ disjoint from computable $\mathbb{N}$.
4. **`L7` (Non-Adelic Cycle Equation & Steinberg Identity Kill):**
   - **`L7a`:** Relaxing exponent order $0 = A_0 < \dots < S$ to free exponents mod $\mathrm{ord}_D(2)$ yields solutions at the exact random rate (`(3,5,5)`: `3` vs `3.2`; `(4,7,47)`: `264` vs `258.9`; `(5,8,13)`: `1595` vs `1595.1`). The obstruction is Archimedean exponent ordering, invisible to Brauer groups. Local prime biases $p\cdot\mathbb{P}(Q(A) \equiv 0 \bmod p) - 1$ decay exponentially as $e^{-c K}$ (`(17,27)`: `~10^{-2}`; `(41,65)`: `~10^{-9}`; `(53,84)`: `+2.2×10^{-13}`): singular series is $1 + e^{-c K}$.
   - **`L7b`:** Each odd step $(3x + 1) + (-3x) = 1$ yields $\{2^a x', -3x\} = 1 \in K_2(\mathbb{Q})$, a **Steinberg identity** holding for every integer $x$ (cyclic or not, and equally for $3x - 1$). Every Hilbert/Artin reciprocity law derivable from bilinearity and Steinberg is a zero-margin identity (`N2`-type). Kummer-tower divisibility $(\theta^S - 3) \mid \sum \theta^{\delta_j}$ in $\mathbb{Z}[2^{1/K}]$ yields only a trivial norm inequality (banned Rosetta equivalence).

---

## 3. Kills of Continents 8B & 9A

- **Continent 8B (`*ℕ` / Overspill / Loeb Measure) — `KILLED`:** Nonprincipal ultrafilters are 1-types of ultrapower elements (unifying Continent 6 inside 8B). For infinite $H \in {}^*\mathbb{N}$ and standard $t \ll \log_2 H$, $\operatorname{st}(T^t(H)/H) = 3^{o_t}/2^t$ depends only on $H \in \mathbb{Z}_2$ (`L1`); the $+1$ enters only at hyperfinite $t \gtrsim \log_2 H$ (Test 36 pointwise regime). Loeb measure reproduces Terras/Tao; internal Sparse Test 28b with infinite ray start $r_0$ agrees with ${}^*T$ on all of $\mathbb{N}$ (`N5`).
- **Continent 9A (Sum-Product / Incidence / Polytope / SOS on Cycle Set $X$) — `KILLED`:**
  - Every composition $A$ realizes an integer cycle $\{Q(\sigma^j A)\}$ of $3n + D$ (a rational $3n + 1$ cycle $X/D$); real, dilation-invariant sum-product theorems hold on every itinerary and exclude none (`|X+X| = |X\cdot X| = \binom{K+1}{2}`, $E_\times(U)/K^2 \approx 4.1$ at $K = 100, 300$).
  - Incidences are vacuous (`K` incidences on $\le K/k$ $k$-rich lines vs. Szemerédi–Trotter $K^4/k^3$; trivial multiplicative energy $\Theta(K^2)$); best-case integrality input is a banned $K^{1+\varepsilon}$ bump. Tropical/Ehrhart counting reproduces Terras; SOS Lyapunov certificates die by `N5`.

---

## 4. Continent 9B — Disproof Anatomy & Wave 52 Probe R

| Mechanism | Status | Exact Reason |
|---|---|---|
| `M1` Exceptionally small $D = 2^S - 3^K$ | **`KILLED`** | Rhin caps boost at $K^{13.3}$ against $2^{-0.05 S}$ deficit. |
| `M2` Local bias at primes $p \mid D$ | **`KILLED`** | Biases decay as $e^{-c K}$ (`+2.2×10^{-13}` at `(53, 84)`). |
| `M3` Symmetry-forced zero (palindromic $A$) | **`KILLED`** | Reversal sends $(2, 3) \to (1/2, 1/3)$ (`x = 3y/2^a - 3`), not a constant-offset map. |
| `M4` Forward/backward sieve correlation | **`KILLED`** | Mod $2^m$ and mod $3^j$ are exact CRT-independent up to $2^m 3^j$. |
| `M5` Conway-style computation embedding | **No mechanism** | FRACTRAN escapes rely on carry-free multiplicative registers destroyed by `+1` carries. |
| **`M6` `2`-adic regeneration conspiracy** | **Low-prior residual probe** | Known supply is $O(\log n)$ ($v_2(c \cdot 3^n - r) \le \log_2 n + 2$); linear-rate regeneration of rising periodic parity runs past Pass 1 failed at rank $\le 2$ (`1,290` seeds: max `16` vs random `19`). Queued for cheap Wave 52 Gate-0 seal (**Probe R**, rank $\le 4$ + non-periodic compression/autocorrelation check). |
