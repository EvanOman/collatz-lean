# Wave 88 Synthesis & Autopsy — Heavy-Path Ambush Kills Pointwise `LDE`, Exact Monotone `M_n` to `n = 23`, & Direct 10-Line Bridge `Theorem P3` (`M_∞ > 0 ⟹ δ_log(Basin(1)) > 0`) (`Test 82`)

> **Epistemic Status:** **Pointwise `LDE` on fixed `{D_n ≤ κ_0}` (`κ_0 ≥ 0.10`) `KILLED` by the late-born heavy-path ambush** (`min N_{\mathrm{eff}}` flat at `6–8` / `17–26`, `δ_{\max}` flat at `0.30` / `0.22`), while a floor-relative window `{D_n ≤ 1.1 M_n}` survives numerically (`min N_{\mathrm{eff}}: 7.9 → 268`, every new minimum for `n ≥ 9` born within `6%` of `M_n`); **exact monotone `M_n` pushed to `n = 23`** (`M_{23} = .036486`, greedy UB `M_{33} ≤ .0338`, `n(1 - M_{n+1}/M_n) ≈ 0.43` flat — no flattening to `0.031` yet); and **Pillar 3 closes unconditionally via `Theorem P3`**: `∑_{k ≤ K} W_k(x) ≥ ∑_{n ≤ K/6 + 1} D_n(x) - (12/5) 2^{-0.069 K}`, yielding `M_∞ > 0 ⟹ δ_log(Basin(1)) ≥ M_∞/(24 ln 2) > 0` AND `∑ M_n = ∞ ⟹ ∑_{Basin(1)} 1/x = ∞` directly in 10 lines (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 82** in [`docs/STATUS.md`](../../docs/STATUS.md).

---

## 1. Pillar 1 — Heavy-Path Ambush on Gap Lemma `LDE` (`[P][C]`)

Using class symmetry `D_n(2x) = 2 D_n(x)` (`x ≡ 1 mod 3`), cyclic recursion `D_n(x) = (3/4) D_{n-1}((4x-1)/3) + D_n(4x)/4`, tilted `b_i ~ Geom(3/4)` representation (exact Haar-tilted mean halvings `= 2`), and the **No-Dive Lemma** (`min_{x' ≡ x mod 3^n} D_{n+j}(x') ≥ M_{j+1} D_n(x)`, giving `δ(x) ≤ 5/7` unconditionally):
- **Fixed `{D_n ≤ κ_0}` (`κ_0 ≥ 0.10`) KILLED (`[P][C]`):** Exhaustive DP over all class-1 `x mod 3^n` (`n = 4..15`) gives flat `min N_{\mathrm{eff}} ≈ 6–8` (`κ_0 = 0.20`) and `17–26` (`κ_0 = 0.10`), `max wt/D = 18–36%`, and non-decaying `δ_{\max} = 0.30` / `0.22`. Mechanism (`[P]`): sibling bound `D_n(x) ≥ ω_n + (1/16) ∑_{i < n} ω_i M_{n-i}` forbids *early* heavy paths but permits late-born `-1`-tracking heavy paths (`∑ ω_i ≤ 3 ω`); a single trit reduces the last-step family to `2/7` of its mass (not `0`), matching `δ_{\max} ≈ (5/7) × family share`.
- **Floor-Relative Window Survives Numerically (`[C]`):** On `{D_n ≤ 1.1 M_n}` (`n = 8..15`), worst-case `min N_{\mathrm{eff}}` grows `24.3 → 268` (`~e^{0.33 n}`), `max wt/D` drops `0.160 → 0.035`, and `δ_{\max} √min N_{\mathrm{eff}} ∈ [0.8, 1.5]`. Every new minimum for `n ≥ 9` is born from a parent within `6%` of `M_n` (height-profile criterion `δ(x) ≤ 1 - (1 - δ_n) M_n / D_n(x)` binds only on `[1, 1.25) M_n`).

---

## 2. Pillar 2 — Exact Monotone `M_n` to `n = 23` & Greedy UBs to `n = 33` (`[C]`)

Rigorous lower-bound `F`-tables (`F_{j, t} = max(L_{\mathrm{acc}} F_{j-1, t-1}, min_d F_{j+1, t})`, `j ≤ 15`) + weight-pruned DFS yield exact `M_n` (`M_{16}` matching full DP):
- `M_{15} = .044113`, `M_{16} = .042929`, `M_{17} = .041750`, `M_{18} = .040424`, `M_{19} = .039776`, `M_{20} = .039012`, `M_{21} = .037910`, `M_{22} = .037432`, **`M_{23} = .036486`** (`F`-table rigorous LBs: `M_{24} ≥ .02419`, `M_{25} ≥ .02258`; minimizer `N_{\mathrm{eff}} = 477 → 2,598`, slowing at `n = 20..23`).
- Greedy one-trit descent UBs: `M_{24} ≤ .03625`, `M_{27} ≤ .03524`, `M_{30} ≤ .03451`, **`M_{33} ≤ .0338`**.
- **No flattening yet:** Local exponent `θ_{\mathrm{loc}} = -Δ ln M / Δ ln n` stalls near **`0.44`** (`0.85 → 0.68 → 0.44 → 0.45`), and `n(1 - M_{n+1}/M_n) ≈ 0.43` is flat over `n = 15..22` (borderline non-summable: if `θ ≈ 0.44` persists, `M_n` crosses `0.031` near `n ≈ 33–34`, leaving `M_∞ > 0` vs `M_n ~ c n^{-0.44} → 0` unresolved).

---

## 3. Pillar 3 — Direct 10-Line Unconditional Bridge `Theorem P3` (`[P][C]`)

- **Path Identity & Uniform Chernoff Tail (`[P]`):** Writing `W_k(x)` via `L_{\mathrm{acc}}` paths `γ` plus `k - e_γ` trailing halvings gives `∑_n D_{n+1}^{\le K}(x) ≤ ∑_{k=0}^K W_k(x) ≤ (10/3) ∑_n D_{n+1}^{\le K}(x)`, and Chernoff on `b_i ~ Geom(3/4)` (`𝔼[2^b] = 3/2`) gives uniform tail `D_{n+1}(x) - D_{n+1}^{\le K}(x) ≤ 2 · 6^n · 2^{-K/2}`.
- **`Theorem P3` (`[P][C]`):** For every unit `x ∈ ℤ_3^×` and every `K ≥ 1`:
  $$\sum_{k = 0}^{K} W_k(x) \;\ge\; \sum_{n = 1}^{\lfloor K/6 \rfloor + 1} D_n(x) - \frac{12}{5}\,2^{-0.069 K}.$$
  Taking `x = 1` (loop factor `≤ 4`) yields unconditionally:
  $$\sum_{\substack{c \text{ odd},\, c \in \mathrm{Basin}(1) \\ c < 2^K}} \frac{1}{c} \;\ge\; \frac{1}{4}\sum_{n = 1}^{\lfloor K/6 \rfloor} D_n(1) - O(1) \;\ge\; \frac{1}{4}\sum_{n = 1}^{\lfloor K/6 \rfloor} M_n - O(1),$$
  so **`M_∞ > 0 ⟹ δ_log(Basin(1)) ≥ M_∞ / (24 ln 2) > 0`** AND **`∑_{n ≥ 1} M_n = ∞ ⟹ ∑_{x ∈ Basin(1)} 1/x = ∞`** directly (verified at `K = 64`, `1.5 × 10^8` paths: `17.241 ≤ 36.448 ≤ 57.471`; `D_{15}(1) = .4589`, `D_{21}(1) = .3757`). Map-agnostic (`3n - 1` verbatim); pointwise `M_∞ > 0 ⟹ liminf m_k > 0` remains open.
