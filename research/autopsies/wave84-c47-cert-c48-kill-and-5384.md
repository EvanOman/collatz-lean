# Wave 84 Synthesis & Autopsy — Continent 47 Stage-2 Certification (`A1–A4` & `Theorem R′`), Continent 48 (`×3` Base-6 Boundary CA) Kill (`Lemmas V, Δ, P`), & `T_{53/84}` Criticality Confirmation (`Test 78`)

> **Epistemic Status:** **Continent 47 (`Driven-Register Normal Form`, `Theorem C`, `Theorem R`, & new quantitative `Theorem R′`) `STAGE-2 CERTIFIED`** and promoted into §4 of [`research/theorems/rcwa-haar-entropy-classification.md`](../theorems/rcwa-haar-entropy-classification.md) with four mandatory amendments (`A1–A4`, fixing Wave 83's false injective-encoding corollary); **Continent 48 (Boundary-Driven Kari Base-6 `×3` CA delay-line / glider / echo) `KILLED`** (`Lemmas V, Δ, P`: `I(κ⃗; readout) = 0` identically on Haar registers, lossless delay `≤ log_2 |κ|`, `×3` base-6 is a partitioned reversible CA); and **`T_{53/84}` criticality census confirms the `S^{-3/2}` cycle-length power law across `3.5` decades** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 78** in [`docs/STATUS.md`](../../docs/STATUS.md).

---

## 1. Mission 1 — Stage-2 Referee of Continent 47 (`A1–A4` + `Theorem R′`)

All three core components cleared hostile refereeing and exact arithmetic stress tests (`0/60,000` normal-form failures, `0/432,000` `Theorem R′` violations) with four surgical amendments absorbed into Dossier #4:
- **A1 (Floor/Euclidean convention):** Truncating division fails on `14,892` negative-`n` cases; `u = ⌊n/2^a⌋, 0 ≤ i < 2^a` is exact across all `n, r_i ∈ ℤ` (`a = 1` included).
- **A2 (`M = 2^a m` scope):** Odd `m` yields controller state set `ℤ/2^a × ℤ/m` with the same moves `H, G_κ` (holding `u_t mod m` from the initial global read `ρ_0`), NOT equivalence to a `2^{a'}`-table (`T_12` is `2`-adically discontinuous).
- **A3 (`Theorem C` scope):** `v_2(multiplier) = -k < 0` alone kills all **uniformly-bounded-delay** register compilers (`n ↦ n + A`, `n ↦ 2n`, linear `Ax + B`, exponential `g^x`), leaving data-dependent delay open.
- **A4 (`Theorem R` corollary repaired + `Theorem R′`):** Wave 83's "injective encoding" corollary was refuted by `c ↦ T_8^c(3)` (injective, real-time for `inc c`, tracking Antihydra `w ↦ ⌊3w/2⌋` from `w_0 = 2`, aperiodic mod `8` and mod `12` with `T_8(3) ↔ T_12(3)` identical under `7 ↔ 9`). Repaired to **branch-factoring scope** (machine control determines `(parity, r_{n mod M})`), strengthened quantitatively by **`Theorem R′`**: `N` repeats of a length-`k` block from a non-cycle point force `2^{kN} ∣ D n - c` (`kN ≤ log_2 |D n - c|`).

---

## 2. Mission 2A — Continent 48 (Boundary-Driven Kari Base-6 `×3` CA): **`KILLED` (`Test 78`)**

1. **False Lossless Echo Refuted (`[P][C]`):** `u_T ≠ ⌊(3^k u_0 + C_w)/2^T⌋` because `3 ⌊y/2^s⌋ ≠ ⌊3y/2^s⌋`; at step `0`, `⌊(3u + 1)/2⌋ - ⌊3u/2⌋ = 1` iff `u` is odd (erased with probability `1/2`). Across `(k, T) = (8, 11) … (54, 84)` with `δ = 3^{k-1}/2^T → 1.0021`, best-case `G^k H^{T-k}` flip probability stalls at `~26.5%` (`P(Δ_T = 0) ≈ 0.52`), not `100%`.
2. **Three Closing Lemmas (`[P][C]`):**
   - **`Lemma V` (`v_2`-Lock, `0/20,000`):** Lower edge of a perturbation descends `1` bit/step under BOTH `H` and `G` (`G`'s `+1` edge moves only the upper edge), so lossless delay is bounded by `v_2(Δκ) ≤ log_2 max |κ_i - κ_j|` (finite-state memory only; no glider).
   - **`Lemma Δ` (Exact Coupling Chain):** After first contact, `Δ_t` follows an exact absorbing Markov chain (`0` absorbing via `H` at `Δ = 1`), matching `(8, 11)` to all printed digits and coalescing in `300/300` random length-`4,000` critical words.
   - **`Lemma P` (One-Time Pad):** For Haar `u_0`, `u_0 mod 2^L ↦ (b_0, …, b_{L-1})` is a bijection, so **`I(κ⃗; readout) = 0` identically** for every message and adaptive controller (verified exhaustively for `B = 1, 4, 5`). Writing base-6 digits `d = 2h + p`, `×3` is the partitioned reversible CA `d'_i = 3 p_i + h_{i-1}` (`0/2,000` failures), which relocates injected bits into the dropped stream and one-time-pads them (`u_0` fixed also yields only `3–21 / 256` distinct 8-bit readouts).
3. **Strategic Stop:** Any further `{T_r}` programmability axis hits Mahler/Antihydra-hardness and Haar-typical `F4` — closed cleanly.

---

## 3. Mission 2B — `T_{53/84}` Criticality Census & `S^{-3/2}` Confirmation (`[C]`)

- **`T_{53/84}` (`r = (13, 9, 7, 1, 9, 9, 3, 15)`):** Trap-free, `p_odd = 53/84` (`+2.263 × 10^{-5}` above `1/log_2 3`, marginally expanding `+3.586 × 10^{-5}` bits/step), exact Cramér rate **`I = 6.677 × 10^{-10}` bits** (`78,000×` below `T_crit`, `7.5 × 10^7×` below Collatz, `σ^2 = 0.5532`). Census (`starts ≤ 10,000`, resolved at cap `10^6`) finds `7` cycles including **`(S, K) = (485, 306)`** (exact CF convergent, `x_min = 11,053`) and **`(7,210, 4,549)`** (`x_min = 4,003`).
- **Pooled `53/84` Census (`576` tables, `2,178` cycles, longest `S = 13,309`):** Binned cycle counts over `[lo, 4 lo)` for `lo = 4, 16, 64, 256, 1024, 4096` give `count × √lo = 1462, 1368, 1616, 1552, 1024, 1408` (flat within `±25%` over `3.5` decades), confirming Wave 83's **`S^{-3/2}` critical cycle-length power law**.
