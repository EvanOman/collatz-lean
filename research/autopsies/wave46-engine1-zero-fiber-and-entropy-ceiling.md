# Wave 46 Fast-Kill Autopsy — Engine #1 (High-Order Zero Fiber, Two-Sided Window Separation & 0.05 Entropy Ceiling)

> **Epistemic Status:** `KILLED` (Mechanisms 1A and 1B fast-killed; Mechanism 1C capped below global threshold, **0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 33** in [`docs/STATUS.md`](../../docs/STATUS.md).

---

## 1. Fast-Killed Mechanisms

### Mechanism 1A — Two-Sided Window Separation (`2^P 3^{L_b} ∣ x_i - x_j`): `KILLED`
- **Why it is a tautology:** Sharing a forward `2`-weight `P` and `L_b` backward odd steps is **identical** to congruence `x_i ≡ x_j (mod 2^P 3^{L_b})`. Thus `|x_i - x_j| ≥ 2^P 3^{L_b}` merely restates that the cycle elements `x_j` are distinct integers.
- **Ceiling:** Pigeonhole forces a repeated window only up to length `≈ log_4 K`, yielding `x_max ≥ K^{0.65}` (weaker than trivial `x_max ≥ 3 K`).
- **Control failure:** Holds verbatim on `3x - 1`, `3x + 5`, `5x + 1`, and `𝔽_2[t]`.

### Mechanism 1B — High-Order Macroscopic Primes (`ord_p(2) ≫ K`) on the Zero Fiber `Q(a) ≡ 0 (mod p)`: `KILLED`
- **Why it is circular:** For `p ∣ D`, the cycle map on `ℤ / p ℤ` is `x ↦ x + b Q / 2^S`. Setting `Q ≡ 0 (mod p)` collapses the monodromy to the identity (every residue mod `p` is fixed — a `p`-parameter family carrying zero information about `x_j`).
- Lifting to `mod p^2` recovers `x ≡ b(Q/p)/(D/p) (mod p)`, which is the definition of `x` itself.
- `ord_p(2) ≫ K` never enters along a single cycle because no two powers of `2` are compared mod `p` once `Q ≡ 0 (mod p)`.

---

## 2. Resolution of the `0.05 K log 3` Entropy Deficit Puzzle

- **Logarithmic corridor sharpening (`PROVED`, calibration only):** Because cycle elements are distinct and coprime to `6`, `Λ = S ln 2 - K ln 3 ≤ ∑ b/(3 x_j) ≤ b/3 + (b/9) ln K`. The open corridor is `Λ ∈ [K^{-C}, O(b log K)]` rather than `o(K)`.
- **Scale-by-scale localization:** Every `n`-bit parity window is a residue mod `2^n`, and every `L`-step backward window is a residue mod `3^L`, giving all-scale entropy deficits:
  - **(E2)** `H(μ mod 2^n) ≤ n · H(K/S) ≈ 0.95 n` (`2`-adic codimension `0.05`),
  - **(E3)** `H(μ mod 3^L) ≤ 1.506 L ≈ 0.95 L log₂ 3` (`3`-adic codimension `0.05`).
- **Why the `0.05` deficit stalls (`Test 33`):** Taking `2^n` just above `x_max` gives `x_max ≥ (1/2) S^{1 / H(K/S)} ≈ (1/2) S^{1.0527}`. For every depth `n > log₂ x_max`, the residue mod `2^n` *is* the integer itself, so the bound `log₂ S ≤ 0.95 n` becomes completely slack. Nearly all of the `0.05 K log 3` deficit sits at depths `n ∈ (log₂ x_max, S]` where residue counting sees nothing.

---

## 3. Mechanism 1C (Adelic Transversality / Shmerkin–Wu) — Capped, Not Promoted
- Combining `(E2)` (`0.05` `2`-adic codimension) and `(E3)` (`0.05` `3`-adic codimension) via a hypothetical discretized Furstenberg / Shmerkin–Wu intersection bound gives total codimension `0.10`, i.e., `K ≤ x_max^{0.90 + ε}` — which wins **only if `x_max < K^{1.11}`** (banned incremental `K^{1+ε}` regime!).
- Winning globally when `x_max = K^A` requires total codimension `> 1 - 1/A`, whereas all-scale entropy alone supplies `0.10`.
- **Decision:** Do **NOT** promote 1C to Stage 1; keep the `0.05`-deficit depth wall and 1A/1B tautologies logged as **Test 33** so future cycle engines target depths `n > log₂ x_max` directly instead of all-scale residue entropy.
