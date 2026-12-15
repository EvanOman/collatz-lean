# Wave 97 Synthesis & Autopsy — `Theorem Div-Sing` Stage-2 Certification (Dossier #6), Joint `ℤ_2 × ℤ_3` Asymmetry Kill, & Continent 65 (Bipedic Series) Kill (`Test 91`)

> **Epistemic Status:** **`Theorem Div-Sing` `STAGE-2 CERTIFIED` and published as Permanent-Theory Dossier #6 in [`research/theorems/divergent-orbit-3adic-singularity.md`](../theorems/divergent-orbit-3adic-singularity.md)** (errata `E1–E4` absorbed, exact certified `Fraction` brackets `< 1.5 × 10^{-13}` for `q = 3, 5, 7`, Borel-`E` graph domination, 3-line ultrametric maximal-ball proof, and self-contained `o(K)` drift proof without Wave 31B); **Part 1B (`q = 3` vs `q = 5` joint `ℤ_2 × ℤ_3` asymmetry) `KILLED`**; and **Continent 65 (Bipedic `ℝ` vs `ℚ_2` dual-convergent series `F_q(t)`) `KILLED` (`Test 91`)** as a restatement of Wave 79 `Prop A`, Bernstein's `Φ`, and Wave 31B, while banking the exact Euler-product formula `α = x_0 ∏(1 + 1/(q n_j))`, the universal bounded-offset rationality control (`r_k ∈ {1, 3, 5, 7}`), and the null supercritical low-`3`-adic-dimension structured-prefix probe (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 91** in [`docs/STATUS.md`](../../docs/STATUS.md).

---

## 1. Mission 1A — `Theorem Div-Sing` Stage-2 Hostile Audit: **`STAGE-2 CERTIFIED`**

All four errata/strengthenings (`E1–E4`) discovered by the hostile referee audit are absorbed directly into [`research/theorems/divergent-orbit-3adic-singularity.md`](../theorems/divergent-orbit-3adic-singularity.md):
- **`E1` (Real misstatement repaired, `[P][C]`):** Because `H_2(p)/(p log_2 q) ↑ 1` as `p ↓ p_c(q)`, there is **no** uniform dimension ceiling `< 1` on the full `c_*(q)` mass. The certified statement is the spectrum `ν(\overline{\dim}_{\mathrm{loc}} ≤ s) ≥ (θ_q - p_s(q))/(1 - p_s(q))` for every `s ∈ (H_2(θ_q), 1)` (approaching `c_*(3) = 0.05586957` as `s ↑ 1`), plus qualitative positivity at `s = H_2(θ_q)`.
- **`E2` (`ρ_0` structure dropped, `[H]`):** Wave 96's claim that the `0^ℤ`-component `ρ_0` lands near-uniformly on `ℤ_q^×` is unproven; only `ρ_0(qℤ_q) = 0` is used or claimed.
- **`E3` (General `2^a`-periodic table ceiling, `[P][C]`):** Replaced `H_2(p)` by `h_μ(T_r) ≤ 1`, explaining `W8` (`0.7299`) and `T_8` (`0.6309`) cleanly; proved method-sharpness of `c_*(q)` via the extremal mixture `(1 - c_*) Bernoulli(p_c) + c_* δ_{1^ℤ}`.
- **`E4` (Major strengthening, `[P]`):** Dropped Wave 31B completely via `log_2 x_N = log_2 x_0 + K log_2 q - N + ∑ log_2(1 + d/(q x_t))` (`o(K)` as `x_t → ∞`), plus exact Borel-`E` graph domination `ν(E) ≥ μ̃(U_∞ ∩ π_q^{-1} E)`, elementary 3-line ultrametric maximal-ball proof of `Haar(D_ν) = 0` (zero martingales), genuine full-`k` `\limsup` via `n_k = min{n : K_n(ω) = k}`, and exact `Fraction` interval brackets (width `< 1.5 × 10^{-13}`) for `q = 3, 5, 7`.

---

## 2. Mission 1B — Joint `ℤ_2 × ℤ_3` `q = 3` vs `q = 5` Asymmetry: **`KILLED`**

- **Realized by `3n + 1` itself (`[P]`):** Simultaneous `2`-adic and `3`-adic singularity on the diagonal `ℤ ↪ ℤ_2 × ℤ_3` is already realized by `3n + 1`'s negative cycles `-1, {-5, -7, -10}, -17` (`δ_{(-1, -1)}`, atomic & purely singular) and by `3n - 1` (`F1`).
- **Arithmetic & control correction (`[P]`):** `2θ_q - 1 > 0 ⟺ q < 4` is plain arithmetic (`F1`-blind across all `3n + d`), while `5n + 1` still carries `c_*(5) = 0.012712 > 0`. Moreover, `W8` does **not** have a `2`-adic singular floor (its unique a.c. invariant measure is the `Theorem H` Markov measure with `p = 98/113 > θ`; only its `3`-adic dim `≤ 0.730` is forced, already `F8`). Adds nothing beyond Wave 73 `Test 67`.

---

## 3. Mission 2 — Continent 65 (Bipedic `ℝ` vs `ℚ_2` Dual-Convergent Series `F_q(t)`): **`KILLED` (`Test 91`)**

### Prior-Art Overlap & Bijection Collapse (`[P][C]`)
1. **Overlap with Wave 79 `Prop A` & Bernstein (`[P][R]`):** The dual-sum identity `F_q(t) = ∑ 2^{t_j}/q^{j+1}` (`= -x_0` in `ℤ_2`, `= c_∞ > 0` in `ℝ`, vanishing on eventually periodic words) is **Wave 79 `Prop A`** (`α ≡ ξ`, `T_8` reproducing `α = 6.4890820115…`, Kesten slope `0.344–0.354` vs `0.349`) combined with Bernstein's `2`-adic inverse `Φ` (`Q ∘ Φ = id`).
2. **Exact Euler-Product Formula (banked as new, `[P][C]`):** Writing `α_k := x_0 + c_{t_k} = 2^{t_k} n_k / q^k` yields
   $$\alpha \;=\; x_0 \prod_{j=0}^\infty \left(1 + \frac{1}{q n_j}\right), \qquad c^{\mathbb{R}} < \infty \;\Longleftrightarrow\; \sum_{j=0}^\infty \frac{1}{n_j} < \infty$$
   (verified with `0` exact-`Fraction` violations along `5n + 1` from `x_0 = 7`, `146` odd steps, and `3n + 1` from `x_0 = 27`, `156` odd steps), unifying Wave 31B's two finiteness theorems into a single Euler product.
3. **Bijection is circular (`F6`, `[P][C]`):** The exact bijection `Div(ℕ) ↔ {strictly increasing t : Φ(t) ∈ -ℕ in ℤ_2 and c^ℝ(t) < ∞}` holds verbatim (verified on `5n + 1`, `3n - 1`, `3n + 1`, and random words) but is a **16th Rosetta equivalence** (`divergence ⟺ ∑ 1/n_j < ∞`).

### Rationality of `α` (`OPEN [H]`) & Controls (`[P][C]`)
- **Bounded-offset control kills all offset-blind rationality proofs (banked as new, `[P][C]`):** For **every** real `α > 0` (including rationals!), choosing odd `n_k` with `τ_k := (3/2)^k α - n_k ∈ [3, 5)` forces `r_k := 2 n_{k+1} - 3 n_k ∈ {1, 3, 5, 7}` and `α = n_0 + ∑ r_k 2^k / 3^{k+1}` (verified over `400` steps for `α ∈ {1, 7/3, 22/7, 1000001/3}`). Rationality of `α` therefore cannot be refuted without the exact rule `r_k ≡ 1`.
- **Ridout & CF numerics (`[P][C]`):** Natural approximants satisfy `error · n_k ≍ α τ_k ≥ α/q` (missing Ridout by `q^{-εk}`, mirroring `Test 21`). Across `5n + 1` (`x_0 = 7, 21, 41`), `W8` (`x_0 = 1`), and `T_8` (`x_0 = 3`) (`6.8k–13.3k` odd steps, `399` CF terms), partial quotients match Gauss–Kuzmin (`Khinchin ∈ [2.44, 2.84]`, `P(a = 1) ∈ [0.394, 0.437]`), excluding rational denominators `≤ 10^{197}` (`T_8`, rigorous) and `≤ 10^{211}` (conditional). No transcendence/Mahler contradiction exists because transcendence of `α` is permitted; `3n + 1` differs from `5n + 1` only by drift sign (no `F1`/`F8` separation).

### Structured-Prefix Counterexample Probe: **NULL (`[C]`)**
- Across **36 structured supercritical & `3`-adic-attractor prefixes** (`L ∈ {64, 128, 256, 512}`: upper Christoffel `p ∈ {0.635, 0.65, 0.70, 0.75}`, `W8`-extracted `p = 0.87–0.94`, and `3`-adic rational attractors `z ∈ {-1, 1/2, -1/5, 1/7}`, compared to `12–20` matched-weight random controls):
  - **Greedy `3`-adic attractor fact (`[P][C]`):** Only `z = -1` (`x_0 = 2^L - 1`) is supercritical; `1/2, -1/5, 1/7` force subcritical `p ≈ 0.38–0.50`.
  - **Immediate `1`-step thermalization (`[C]`):** Post-horizon odd density (`0.44–0.53`), peak `log_2(x_t/x_L) ≤ 4` bits, glide (`1–12` steps), and `σ_tot/L` (`3.2–8.7`, `|z| ≤ 1.65` except one `W8` `L = 512` `z = +2.51` expected across `~72` tests) all match random controls. `3`-adic entropy increments jump immediately from **pre `0.01–0.62` to post `0.82–0.94`** (identical to random controls), extending `Tests 40 & 43` to the low-`3`-adic-dimension class.
