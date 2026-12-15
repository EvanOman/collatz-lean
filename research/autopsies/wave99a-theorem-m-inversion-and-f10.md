# Wave 99A Synthesis & Autopsy — Inversion of `Theorem M`, Sharp `c_* (\log X)^2` Escape-Edit Threshold (`Theorem III`), Switchable Density-`1` Family & Meta-Barrier `F10` (`Theorem IV`), & Protected Inverse-Tree Reduction (`Test 93`)

> **Epistemic Status:** **Four new permanent-theory theorems (`Theorems I, IIa/IIb, III, IV`) + Meta-Barrier `F10` (*Loss of Inverse-Edge Pairing*) proved & verified, killing Engines I–III as direct Collatz proofs (`Test 93`) while overturning our prior reading of `F4` via Mazur (2026) and isolating a sharp Wave 100 Protected-Inverse-Tree Gap Lemma** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 93** in [`docs/STATUS.md`](../../docs/STATUS.md).

---

## 1. Inverting `Theorem M` & The `F4` Converse on `3n + 1` (`[P][R]`)

1. **Exact active enemy separation (`[P]`):**
   - `F1` (`3n - 1`) refutes only sign-uniform `NoCycles` (`NC`), NOT `NoDivergence` (`ND`) or `FiniteCycles` (`FC`).
   - On the ordered lattice `ℕ` with even rule `T(2i) = i` and odd rule `2T(x) = 3x + d(x)` (`d(x) ∈ 1 + 6ℕ_0`), requiring **every slot `3i + 2`** to receive an odd input uniquely forces `d(x) ≡ 1` (`t_0 = 0`, then `t_i = 0` inductively — no injectivity hypothesis needed).
   - **Well-ordering & forward–backward coupling (`[P][C]`):** For the least member `m = min(ℕ \ Basin(1))`, every forward iterate AND every backward ancestor of every forward iterate is `≥ m`. Writing `w` (length `t`, `i` odds) forward from `m` and any `v` (length `s`, `j` odds) ending at `T^t(m)` gives `(2^s 3^i - 2^t 3^j) m ≥ 2^t Q_v - 2^s Q_w` (ruling out `15` via `13 → 20` even though `15` stays `≥ 15` and has no smaller direct ancestor).
2. **`F4` has a converse on the actual `3n + 1` map (`[P][R]`):**
   - By **Lech Mazur (Sept 2026, Lean-verified, *Positive Lower Density of Collatz Predecessors*, Theorem 1.1 & Corollary 1.2)** `[R]`, every fixed `3`-unit `a` (`3 ∤ a`) has **positive lower natural density** of ordinary Collatz predecessors.
   - **Consequences (`[P]`):** (i) Any bad orbit (cycle OR divergence!) visits an odd `3`-unit after one odd step, so **no counterexample component can have density zero**; even **upper logarithmic density `1` of `Basin(1)`** (`\overline{\delta}_{\log}(\mathrm{Basin}(1)) = 1`) now implies the full `Collatz.Conjecture`! (ii) The **actual** `Sparse Test 28b` map does **not** have a density-`1` `Basin(1)`: its ray starts at the `3`-unit `H = 12 · 2^{80} + 1`, so Mazur puts positive lower natural density into escape (the ray is sparse, but its basin is macroscopic!).

---

## 2. Three New Engines Tested & Killed (`Theorems I, IIa/IIb, III`)

### Engine I — Affine-Pair Meeting Clock Separation (`Theorem I`, `[P][R]`)
For positive starts `a n + b, c n + d`, let `J(n)` be the least `max(s, t)` at a common shortcut state (`α := 2 / \ln(4/3)`):
- **Coset lock (`a/c ∈ 2^ℤ 3^ℤ`):** `J(n) ≤ h(n)` on natural density `1` for every `h → ∞` (from Petojević–Tamura, `arXiv:2611.39424`, Thm 13.19 + transitivity of tight meeting clocks).
- **Cross-coset separation (`a/c ∉ 2^ℤ 3^ℤ`):** `J(n) > (α - ε) \ln n` on natural density `1` for every `ε > 0`, and any meeting within `C \ln n` forces one prefix down to `(\ln n)^{O(1)}` (Baker–Wüstholz fixed-number form + Inselmann, `arXiv:2402.03276`, Thm 1.1).
- **Tight finite meeting ceiling:** `J(n) < ∞` with `J(n) > (436 + ε) \ln n` occurs on a density-`0` set (Mazur natural-density `436 \ln u` descent).
- **Kill (`[P]`):** Same-coset replicas repeat identical component labels on positive lower density (`Mazur`), while cross-coset mixing at high altitude is impossible even for `3n + 1`.

### Engine II — Noncommutative Rank-Commutator / Square-Tiled Surface Genus (`Theorems IIa & IIb`, `[P][C]`)
Sorting a primitive shortcut cycle as `z_0 < \dots < z_{S-1}` with time permutation `π`, circular rank successor `ρ`, commutator `κ := π ρ π^{-1} ρ^{-1}`, `b := |\operatorname{supp} κ| ≤ 4(g - 1)`, and genus `g := 1 + (S - \#\mathrm{cycles}(κ))/2`:
- **`Theorem IIa` (`[P]`):** For any constant-offset integer cycle (odd steps increasing, even steps decreasing), the span `W := z_{S-1} - z_0` obeys **`W ≥ ∑_{j=1}^B (2^{r_j} - 1) ≥ 2^{\lceil (S-1)/(4g - 3) \rceil - 1}`** (`B ≤ 4g - 3`, `∑ r_j = S - 1`) via `2^{r-1}`-divisibility along gap-transport chains (verified across all `3n ± 1, 3n + 5, 5n + 1` cycles; broken on non-constant `T_crit` and `T_{53/84}`).
- **`Theorem IIb` (Kill of genus-only obstruction, `[P][C]`):** For every fixed `M` coprime to `6` and infinitely many critical `(K, S)`, at least **`2^{S/3}`** primitive non-integer positive rational cycles have `gcd(\mathrm{denom}, 6M) = 1`, `x_{\min} → ∞`, bounded ratio, **`g - 1 > S/1000`**, and pass the genus-only bound of `IIa` even in unscaled real coordinates (verified on `54,018` primitive cycles `S ≤ 15`, `1,020/1,024` at `(17, 27)`, and `48/48` each at `(576, 913)` and `(1212, 1921)`).

### Engine III — Sharp `c_* (\ln X)^2` Edit Threshold for Hiding an Escape (`Theorem III`, `[P][C]`)
Let `V(x) = \operatorname{oddpart}(3x + d(x))` on odd integers with `d(x) ∈ {1, 7, 13, 19, 25, 31, 37, 43}`, edit count `E(X) = \#\{x ≤ X : d(x) ≠ 1\} = O(\ln^2 X)`, and odd `3`-unit component count `A(X) = \#\{x ≤ X : x ∈ C, 3 \nmid x\}`:
1. **Power-Law Dichotomy (`[P]`):** From `A(22 X) ≥ 2 A(X) - E(22 X)` (every odd `3`-unit has two ordinary `3`-unit parents `< 22 y`), EITHER `A(X) = O(\ln X)` (thin, total odd count `O(\ln^2 X)`) OR **`A(X) ≫_C X^{\ln 2 / \ln 22}`**!
2. **Sharp Lower Bound (`[P]`):** Every thin escaping component costs at least **`c_* (\ln X)^2 - O_C(\ln X)`** edits through `X`, where **`c_* := \frac{1}{6 \ln 2 \ln(3/2)} ≈ 0.59315`** (additive across disjoint thin escaping components).
3. **Exact Attainment (`[P][C]`):** Starting at `h = 109` (`F(x) = (3x + e)/2`, `e ∈ {1, 7}`) and diverting every off-ray unit parent via `D(x) = (3x + e)/4` (`e ∈ {1, 7, 13, 19}`, `+24` if landing on `h`) builds a thin escaping component attaining the exact leading constant `c_*` (verified at `X = 2^{128}, 2^{256}, 2^{512}`: total edits `4,360`, `17,998`, `73,364`).
- **Kill:** The power-law branch is consistent with a second macroscopic basin (cf. `3n - 1`), so `Theorem III` alone cannot forbid a second positive-density component.

---

## 3. `Theorem IV` & New Meta-Barrier `F10` (*Loss of Inverse-Edge Pairing*, `[P][C]`)

Construct an ascending ray `A_i` (`A_0 = h ≥ 109`, `h ≡ 1 mod 6`) and a descending list `B_j` (`B_0 = h`, `B_j → B_{j-1}` via `D` or `D + 6`) meeting at infinitely many verified junctions **`B_j = A_i - 4`, `B_{j-1} = D(B_j) + 6`** (existence proved via irrationality of `\ln(3/2)/\ln(4/3)` + interval-inverse extension lemma; `232` junctions verified computationally, first five for `h = 109` at `(1, 2), (3, 5), (5, 8), (12, 18), (266, 376)` giving cycle lengths `3, 5, 5, 17, 612`), and repair off-list vertices using `O(X^{1 - η})` edits to freeze convergence to `1` unconditionally without assuming Collatz (`126,614` frozen vertices through `200,000`).

> **`Theorem IV` & Meta-Barrier `F10` (`[P][C]`):** On the resulting computable family of bounded-offset maps (`d ∈ {1, 7, …, 43}`) indexed by binary junction switches `σ`:
> 1. Every map has the **EXACT SAME density-`1` `Basin(1)`** (complement `\{2^j x : x ∈ L\}` of size `O(\ln^2 X)`), **EXACT SAME shortcut indegrees pointwise**, and **EXACT SAME `#V^{-k}(y)` odd preimage counts at every odd target `y` and every depth `k`** (verified through depth `200` on `776` paired settings).
> 2. In paired mode, the number of non-root primitive cycles equals the number of `1`s in `σ` (finitely many `1`s `⟹` one escaping component + `FC`; infinitely many `1`s `⟹` `ND` + `¬FC`, making `ND` `Π⁰₂`-complete and `FC` `Σ⁰₂`-complete on the uniformly total computable family).
> 3. In one-way mode (and in the `O(\ln X)`-edit positive-density version without background repair), even the **entire asynchronous coalescence relation** is identical between escaping and cycling realizations.
>
> **Meta-Barrier `F10`:** Any argument losing the **exact pairing/attachment of high incoming inverse paths to specific low targets** — even knowing the full `Basin(1)`, exact off-basin size, and all `#V^{-k}(y)` counts at every depth — cannot decide `ND` or `FC`.

---

## 4. Protected Inverse-Tree Reduction & Wave 100 Gap Target (`[P][C]`)

On `Theorem III`'s power-law branch (`N = A(Y)` odd unit targets `≤ Y`), marking all `r = O(Y^{1/6}) = o(N)` edited inputs through `Z = ⌈\exp((22 Y)^{1/12})⌉` leaves at least **`N - r`** odd unit parents `y` in the edited component whose **entire ordinary inverse trees miss all edits up to `Z`** (`cuts.py`: `34 / 330 / 3,262` untouched parents for `33 / 333 / 3,333` targets). This reduces upgrading `Theorem III`'s power-law branch to positive lower density (identifying `c_*` as the exact leading edit cost of a zero-density escape component) to one concrete Gap Lemma: whether deleting `≤ B \ln^2 t` odd vertices above `\exp(y^{1/12})` leaves positive lower natural density of ordinary predecessors of `y`.
