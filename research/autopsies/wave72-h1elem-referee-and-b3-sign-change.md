# Wave 72 Synthesis & Autopsy — `Theorem H1-elem` Forward Stage-2 Certification + Backward Repair, `B_3(S)` First Sign Change at `S = 51` (`AR(1)` Persistence), & Off-Critical `S^{-c}` Ceiling (`Test 66`)

> **Epistemic Status:** **`Theorem H1-elem` forward direction (`p log_2 q > 1`, all odd `q ≥ 5`) `STAGE-2 CERTIFIED` (ZERO Ridout/Schlickewei/Tao); backward direction (`p log_2 q < 1`, including Collatz `q = 3`) `LEAK B1` caught & repaired at `STAGE-1` (`Lemma E′` + `D1′` + hypergeometric `D2′`, queued for Wave 73 independent Stage-2 referee); Wave 71's `B_3(S) > 0` anomaly `RESOLVED` (first sign change at `S = 51`, exact `A_S = (4/3) A_{S-1} - 2 D_{S-1}` AR(1) persistence `φ_3 = 0.943`); `Lemma E` off-critical accounting ceiling `SEALED` at `S^{-c}` (`O(log S)`)** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 66** in [`docs/STATUS.md`](../../docs/STATUS.md).

Tags: `[P]` proved, `[C]` computed, `[R]` cited literature, `[H]` heuristic.

---

## 1. Mission 1 — Stage-2 Referee of `Theorem H1-elem`

- **Forward Direction (`p log_2 q > 1`, including all odd `q ≥ 5` at `p = 1/2`): `STAGE-2 CERTIFIED` (`[P][C]`):**
  - `Lemma E` (`q^D ≤ |r| 2^n + |c|`, `0 / 1,312` violations) + deterministic-window Chernoff (`P(E) ≤ S^2 e^{-c √S}`, no stopping-time conditioning needed) + `J_0 = ⌈log_q S⌉ + 2` + `D1`/`D2` (`M_0 = max(8, ⌈2 log_2 q⌉)`, `0 / 8,176` violations) + smoothing (`η = S^{-c_1/4}`) close with four minor errata (`E-F1..E-F4`) repaired.
  - Yields completely elementary, effective, all-scale (`𝓑 = ∅`, **zero** Schlickewei/Ridout/Baker/Tao) equidistribution: `|μ_p(y_0 ≡ r mod 2^j) - 2^{-j}| ≤ C S^{-c}` for all `1 ≤ j ≤ c log_2 S`, in particular `|B_q(S)| ≤ C S^{-c}` at `p = 1/2`.
- **Backward Direction (`p log_2 q < 1`, including Collatz `q = 3` at `p = 1/2`): `Leak B1` Caught & Repaired at `STAGE-1` (`[P][C]`):**
  - **Leak `B1`:** Reversing the Bernoulli word makes `J = k - j'` depend on the unseen total weight `k` (not `ℱ^{rev}_m`-measurable).
  - **Stage-1 Repair (queued for Wave 73 independent referee):** Work inside each fixed weight slice `k` with **Lemma `E′`** (`2^{∑ G} ∣ r ⟹ Δn ≤ v_2(r) < J log_2 q - M_0 - 3`, zero Diophantine input), **`D1′`** (`2^{-G}` clean-exit, `0 / 12,887` violations), hypergeometric **`D2′`** (`P(G ≥ a + b)/P(G ≥ a) ≤ (1 + b)(1 - ρ' + 1/L')^b`, `0 / 41,272` violations), and Hoeffding sampling-without-replacement regularity (`≤ S^2 e^{-c S^{1/4}}`), giving `R_rev ≈ 0.2 ln S` forced exits for Collatz without Tao's Prop. 1.17.

---

## 2. Mission 2 — `B_3(S) > 0` Anomaly Resolved: First Sign Change at `S = 51` (`[P][C]`)

Using an exact `O(S · 2^{S/2})` meet-in-the-middle evaluator (`T^S(a + 2^m b) = T^{S-m}(T^m(a) + q^{k(a)} b)`), verified against brute force (`S ≤ 18`), Wave 71 (`S = 33`), and independent splits (`S = 51, 52`):
- **First sign change occurs at `S = 51`:** `A_{50} = +10,233,710 → A_{51} = -9,504,294`, and `S = 51..56` are ALL negative (`A_{55} = -58,970,374`, `A_{56} = -51,223,930`).
- **Exact One-Step Identity (`[P][C]`, `39/39` scales):** For `q = 3`,
  $$A_S \;=\; \frac{4}{3} A_{S-1} - 2 D_{S-1}$$
  (general odd `q`: `A_S = A_{S-1} + ∑_{r < 2^{S-1}} σ_S(r mod q) (-1)^{T^{S-1}(r)}`). Hence `z_S = A_S / 2^{S/2}` follows an AR(1) recursion with persistence **`φ_q = (1 + 1/q)/√2`**: **`0.943` for `q = 3`** (vs `0.849` for `q = 5`, `0.808` for `q = 7`). Innovations are completely sign-balanced (`27/55` positive, mean `+0.03`); under this AR(1) null from `z_1 = 1.41`, `P(no sign change through S = 50)` is `6–16%` (retiring the independent-sign `2^{-33}` coincidence framing).
- **Low-weight drift & open `q = 3` growth base (`[C]`):** Low-weight slices `k ≲ 0.27 S` contribute a smooth positive drift near `(4/3)^S` (`880,827` vs `993,252` at `S = 48`), while the `{1, 2}` cycle accounts for only `8%` (`+6,794`) at `S = 33`. Notably, `|z_S| = |A_S|/2^{S/2}` shrinks from `~1.7` (`S = 30`) to `0.2–0.35` (`S = 50..56`) with shrinking innovation RMS (`0.70 → 0.19`), leaving the true growth base of `|A_S|` open in `[4/3, √2]`.

---

## 3. Mission 3 — Off-Critical Rate Ceiling (`[P][C]`)

| Input | Provable Rate | `j(S)` | Status |
|---|---|---|---|
| `Lemma E + D1/D2` | `S^{-c}` | `O(log S)` | Proved (accounting cap `[P]`) |
| `+` exact pairwise repulsion | at best `exp(-c log^2 S)` | `O(log^2 S)` | `[H]` (saturation is pairwise-consistent `[P]`) |
| `RST`-`ABC` transposition | `e^{-c √S}` | `c √S` | `[H]` transposition |
| Genuine deep-chain / `k`-fold input | `2^{-c S}` | `≍ S` | Unavailable (`F5b`) |

`Theorem 5`-style `κ`-averaging gives an exponential rate only for generic frequencies mod `q^{J*}`, remaining silent on the null set `c = 2t + 1`.
