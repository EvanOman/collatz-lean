# Wave 89 Synthesis & Autopsy — `M_n` Beam Push to `n = 50` (`.03171`), Proof-Obstruction Settlement (Dossier #5 Published), `Theorem P3` Stage-2 Certification, & Continent 52 (`ℤ_6` Joint Dual) Kill (`Test 83`)

> **Epistemic Status:** **`Theorem Φ` + `Theorem P3` (repaired & sharpened) `STAGE-2 CERTIFIED` and published as Permanent-Theory Dossier #5 in [`research/theorems/backward-tree-harmonic-martingale.md`](../theorems/backward-tree-harmonic-martingale.md)**; **`Conjecture W` banked as an open benchmark and PAUSED** (beam UB `M_{50} ≤ .031708` stays above `0.031` with `θ_{\mathrm{loc}}` plummeting `0.44 → 0.08`, yet independent-subtree Böttcher model `s_0 = 0.4366` yields `n^{-1.29}` and pointwise floor anti-concentration is circular without `3`-adic equidistribution); and **Continent 52 (`ℤ_6 = ℤ_2 × ℤ_3` joint Pontryagin dual) `KILLED`** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 83** in [`docs/STATUS.md`](../../docs/STATUS.md).

---

## 1. Mission 1 — `M_n` Settlement (`n ≤ 50`) & Proof-Obstruction Analysis (`[P][C]`)

1. **Beam UBs to `n = 50` & `D_n(1)` to `n = 62` (`[C]`):**
   - Martingale-truncated evaluator (`D_{16}` leaf closure, verified tolerance `≤ 5 × 10^{-6}` reproducing exact `M_{17..23}`) with width-`150..1000` beam gives: `M_{24} ≤ .036252`, `M_{30} ≤ .033940`, `M_{36} ≤ .032894`, `M_{40} ≤ .032372`, `M_{44} ≤ .032032`, **`M_{50} ≤ .031708`**.
   - Local exponent `θ_{\mathrm{loc}} = -Δ ln M / Δ ln n` drops monotonically **`0.44 → 0.27 → 0.16 → 0.14 → 0.08`**, killing Wave 88's `θ = 0.44` power-law extrapolation (`M_{34} ≤ .03312` vs `0.031` predicted); `0.031` is not crossed through `n = 50`. Exact `M_{24}` closes on `30,590 / 30,594` level-`15` classes (`4` lowest-`F` classes exceed 12s).
   - Single-point `D_n(1)` dips to `.3634` (`n = 27`), overshoots to `.556` (`n = 43`), and settles at `0.51 ± 0.01` (`n = 50..62`), matching the renewal prediction `0.497` (`κ̄ = 0.863`, `δ = 1`).
2. **Exact Proof Obstruction (`[P][C]`):**
   - **No-Dive sharpness:** Using only one-step recursion + odometer phases `(2/7, 8/7, 11/7)` gives exact infimum `(2/7)^n`; level-`22` No-Dive improves the unconditional floor to `M_n ≥ (.036486)^{⌈(n-1)/22⌉} = e^{-0.1505 n}` (still exponential, since `c_J = ln(1/M_{J+1})/J > 0` for every finite `J`).
   - **Two sharp barrier models:** (i) `f(x) = c|x - 1|_3^s` satisfies `∫ f = 1`, all `L^p`, `f > 0` a.e., yet `min Y_n ≍ 3^{-sn}`; (ii) the **independent-subtree odometer model** matches `∫ = 1`, `L^p` for `p < 2`, and exact `L^2`-criticality, yet has Böttcher left tail `s_0 = 0.4366` (`((3/16)^s + (3/32)^s)/(1 - 64^{-s}) = 1`) forcing `M_n ≈ n^{-1.29}` and `∑ M_n < ∞` (vs real Collatz `M_{50}/M_{23} ≈ 0.87`, compared to model `0.37`).
   - **Decision:** Bank `Conjecture W` cleanly in Dossier #5 and **pause** (do NOT chase incremental `3^{16}` Krasikov–Lagarias `0.84` bumps — pivot to a brand-new continent!).

---

## 2. Mission 2 — `Theorem P3` Stage-2 Referee & Continent 52 (`ℤ_6` Joint Dual) Kill (`[P][C]`)

1. **`Theorem P3` Stage-2 Certified (absorbed into Dossier #5):**
   - Upper sandwich constant sharpened from `10/3` to **`8/3`** (`8/3 · w` for `c ≡ 1`, `5/3 · w` for `c ≡ 2`).
   - Direct Chernoff `3 ∑_a 2^{-a/2} ≤ 3√2` sharpens the window from `K/6` to **`K/5`** (`-2.62 · 2^{-0.083 K}`; optimal `0.2487 K`).
   - Two flaws repaired: (a) loop factor `4` bounds `w(c)/c` (unweighted odd constant is `1/8`, or `11/72`, giving `δ_log ≥ M_∞ / (20 ln 2)` with even multiples); (b) empty path `n = 0, c = 1` gives `m = 2^K`, so sum over `c ≤ 2^K`.
2. **Continent 52 (`ℤ_6 = ℤ_2 × ℤ_3` Joint Pontryagin Dual) — `KILLED` (`[P]`):**
   - **Single-character collapse:** `Φ(a, b) = 2^{-S} ∑_{v : 3^{K - m(v)} ∣ b} e(c_m R(v)/(2^S 3^K))` collapses to the `Test 38` `R(v)` exponential sum at a `6`-smooth modulus.
   - **Block vanishing & graph degeneracy:** Mid-frequency blocks factor into `Haar ⊗ Syracuse`; top frequencies lie on the graph `y = φ(x)` with exact bilinear norm `1` (`∑_a |Φ(a, b)|^2 = P(m ≥ K - v_3(b))`, zero bilinear cancellation, `F7` Parseval level).
   - **Sign-blindness:** `Φ^{3n-1}(a, b) = \overline{Φ^{3n+1}(a, b)}` (`F1`), sealing the entire `ℤ_6` dual.
