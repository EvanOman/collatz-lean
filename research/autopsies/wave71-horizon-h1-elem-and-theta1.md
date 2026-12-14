# Wave 71 Discovery & Audit — Elementary Off-Critical `CSR` (`Theorem H1-elem` Stage-1, Zero Subspace Theorem!), `B_3(S) > 0` Anomaly, & High-Precision `θ_1 = 0.569 ± 0.002` (`Test 65`)

> **Epistemic Status:** **`Theorem H1-elem` (`|B_q(S)| ≤ C_q S^{-c_q}`, `j(S) = ⌊(c_q/4) log_2 S⌋`, `𝓑 = ∅`, ZERO Schlickewei/Ridout!) discovered at `STAGE-1` for all off-critical slopes `p ≠ 1/log_2 q` (queued for Wave 72 Stage-2 referee); "`B_5` requires Schlickewei" `REFUTED`; `θ_1 = 0.569 ± 0.002 < log_2 3 - 1` `BANKED` (`m ≤ 1500`) while `Λ_n` limit `≈ 4` `DOWNGRADED` (`Λ_{1000} = 9.61`, still rising); unexplained `B_3(S) > 0` (`33/33` scales `S ≤ 33`) queued for Wave 72** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 65** in [`docs/STATUS.md`](../../docs/STATUS.md).

Tags: `[P]` proved, `[C]` computed, `[R]` cited literature, `[H]` heuristic.

---

## 1. Mission 1 — Universal `qn + 1` Post-Horizon Equidistribution (`Theorem H1-elem`)

### 1.1 Exact Gate-0 Enumeration (`S ≤ 33`, `252,786` Identity Checks)
- **Universal identities (`[P][C]`, `0 / 252,786` violations across `q ∈ {3, 5, 7}`):** `y_0^{(q+)}(x) + y_0^{(q-)}(2^S - x) = q^k`, `1 ≤ y_0^{(q+)}(x) ≤ q^k - 1`, exact phase identity `y_0 ≡ ∑_j q^{k - 1 - j} 2^{-(S - i_j)} (mod q^k)`, and exact sign symmetry `2^S B_{q-}(S) = -2^S B_{q+}(S) + 2`.
- **Full `2^S` enumeration (`S ≤ 33`):** `|B_q(S)| ≍ 2^{-S/2}` across all three bases (`rms |B_q| 2^{S/2} = 1.49 / 0.40 / 1.19` for `q = 3 / 5 / 7`; `j = 3` block deviation `max_r |8 freq - 1| · 2^{S/2} ∈ [1, 8]`).
- **Unexplained `B_3(S) > 0` anomaly (`[C]`):** `B_3(S) > 0` for **ALL `33/33` scales `S = 1..33`** (`2^{33} B_3(33) = +83,582`), versus `9` sign changes for `q = 5` and `6` for `q = 7`. Queued for exact slice diagnosis in Wave 72!

### 1.2 Elementary Off-Critical `CSR` (`Lemma E` & `Theorem H1-elem`, Stage-1)
- **Step-by-step free-walk `CSR` (`[P]`):** For any odd `q ≥ 3` (no primitive-root assumption needed; `2^G` is always a unit mod `q^2`), unconditioned `p = 1/2` gives exact independent gap law `P(G = g) = (g - 1) 2^{-g}` with **zero** `E_1` truncation (`no L0, W1–W3, cycle lemma, Lemma C, or K-tail`), proving `Theorem H1a` (`2^{-j} + o_{q,j}(1)`) modulo `Schlickewei({∞, 2} ∪ {p ∣ q})`.
- **Adversarial Surprise — `Lemma E` Eliminates Schlickewei Completely Off the Critical Slope (`[P]`):**
  From `0 ≠ r · 2^n - c ≡ 0 (mod q^D)` (`|r| < ε q^J`, `n > v_2(c)`, `q^J ∤ c`), the trivial size inequality `q^D ≤ |r| 2^n + |c|` gives
  $$D - J \;<\; \frac{n - M_0 - 1}{\log_2 q} - 2 + o(1).$$
  - **Forward budget (`log_2 q > 1/p`, e.g. `q ≥ 5` at `p = 1/2`):** Each black stay lasts `< n / (2 log_2 q)` steps, consuming on average only fraction **`2 / log_2 q < 1`** (`0.861` for `q = 5`, `0.712` for `q = 7`) of the remaining `n`-budget. By Chernoff, `n_exit ≥ 0.05 n_entry` with probability `1 - e^{-c n}`, forcing **`R = ⌊ln S / (2 ln 20)⌋ - 1`** exits from `n ≈ S` down to `√S`.
  - **Stage-1 `Theorem H1-elem` (`q ≥ 5` odd):** Effective, all-scale (`𝓑 = ∅`), **zero Subspace Theorem**: `|B_q(S)| ≤ C_q S^{-c_q}` (`c_5 ~ 10^{-10}` unoptimized), with equidistributed continuation blocks for **`j(S) ≤ (c_q/4) log_2 S`** (extending Korec-dual `5n + 1` growth by `j(S)` steps past the `S`-bit horizon; compatible with `F8` and proving nothing about divergence or `δ(Basin) < 1`).
  - **Backward budget (`log_2 q < 1/p`, e.g. `q = 3` at `p = 1/2`):** Forward ratio is `1.262 > 1`, while the **reverse** direction (`n` increasing, `J` decreasing) consumes fraction **`(log_2 3)/2 = 0.792 < 1`** of the `J`-budget (the exact regime of Tao's renewal Prop. 1.17; Parseval alone is metric and silent on `ξ_0 + t`).
  - **Unified Duality Principle:** `F8` (`log_2 q ≷ 1/p`) is literally walk-vs-hypotenuse transversality: off-critical `CSR` is completely elementary (`forward` for `p log_2 q > 1`, `backward` for `p log_2 q < 1`), and **ONLY the exact critical slope `p = 1/log_2 q` (`E_1(L)` in certified `CSR`) genuinely requires Ridout/Schlickewei!**

---

## 2. Mission 2 — High-Precision `θ_1` (`m ≤ 1500`) & `Λ_n` (`n ≤ 1000`) Gate (`[C]`)

1472-bit fixed-point C computation (`dropped mass ≤ m · 2^{-1408}`, validated to `3 × 10^{-14}` against Python floats):
- **`θ_1 = 0.569 ± 0.002` BANKED:** `128`-frequency geometric mean settles cleanly at `0.5680–0.5693` over `m = 1000..1500` (`max = 0.5708`, pooled `0.5686`), confirming a persistent `0.008` Jensen gap below `3^{-1/2} = 0.5774` and `0.016` below `log_2 3 - 1 = 0.58496`. No crossings of `0.58496` occur past `m = 132`; `∑ |φ_m(1)| · 0.58496^{-m}` saturates cleanly at `37.9467`.
- **`Λ_n` limit `≈ 4` DOWNGRADED:** `Λ_n` rises monotonically `3.56 → 5.08 → 6.55 → 7.98 → 8.95 → 9.61` over `n = 60..1000` (all 8 `{n log_2 3}` bins within `2%`: `9.17–9.35`), refuting Wave 69's `|Λ| ≈ 4` and exact `β = 3/2` ballot prefactor on `n ≤ 1000` (`Theorem A` remains `[P]` modulo `H_θ` + non-vanishing, without a known limiting constant).
