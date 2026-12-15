# Wave 98 Synthesis & Autopsy — Continent 66 (Boolean Hypercube Fourier / Circuits of `f_L`, `S_L`), Continent 67 (`F1` Anatomy, `3n ± d` Census, `S`-Unit MITM `K = 31..50`), & Infinite-Ergodic `F6` Kill (`Test 94`)

> **Epistemic Status:** **Continent 66 (Boolean Fourier / influence / `AC^0`–`TC^0` analysis of `f_L` and `S_L`) `KILLED` (`Test 94`)** while banking four sharp permanent-theory identities (`Theorem MSB-4`, tight `F1` Fourier transfer bounds, `Inf_{w_0}(F) = (q-1)/(2q)`, and refutation of `Inf_i(f_L) → 1/2` for `q = 3` via `Lemma Coal`); **Continent 67** settles `F1` small-`K` asymmetry as Levi ben Gershon + one `K = 7` Poisson hit (`3n ± d` critical census `100%` explained by divisor-Poisson, zero residual sign bias) and extends exact `b_min(K, S+)` through **`K = 34`** (`851`, `5.46 × 10^{12}`, `1.19 × 10^{14}`, `3,607`; all new finds `log_D b ≥ 0.199`, `0` counterexamples); and **infinite ergodic theory of `(ℕ, T)` `KILLED` as an exact `F6` equivalence** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 94** in [`docs/STATUS.md`](../../docs/STATUS.md).

---

## 1. Mission 1 — Continent 66: Boolean Hypercube Fourier Analysis & Circuits (`KILLED`, `Test 94`)

### Banked Permanent-Theory Identities (`[P][C]`)
1. **`Theorem MSB-4` (Exact MSB Influence, `0 / 80` mismatches for `q ∈ {3, 5, 7, 9, 11, 13}`, `L = 4..22`):** For `f_L(x) = (-1)^{T_{q, d}^L(x)}` (`d = ±1`), `B_q(n) = 2^{-n} ∑_{x < 2^n} (-1)^{T^n x}`, and twisted sum `A_q(n) = 2^{-n} ∑_{x < 2^n} (-1)^{T^n x + k_n(x)}`:
   $$\mathrm{Inf}_{L - 1}(f_L) \;=\; \begin{cases} \frac{1 + d \, B_q(L - 1)}{2} & \text{if } q \equiv 1 \pmod 4, \\ \frac{1 - d \, A_q(L - 1)}{2} & \text{if } q \equiv 3 \pmod 4. \end{cases}$$
   By Dossier #2 (`Theorem H1-elem`), `|\mathrm{Inf}_{L-1}(f_L) - 1/2| ≤ C L^{-c}` unconditionally for `q ≡ 1 (mod 4)` (including `5n + 1`), while `q ≡ 3 (mod 4)` reduces to the signed top parity-word coefficient `A_q(n) = \widehat{F_n}([n])` (`|A_3(n)| ≤ 3.4 × 10^{-4}` at `n = 19, 21`).
2. **Exact `F1` Transfer (`[P][C]`):** From `f^-(x) = -f^+(-x) + 2 · 1[x = 0]` (`0` violations `L = 10..20`), parity-word spectra are **identical** (`\widehat{F^-}(S) = -\widehat{F^+}(S) + 2^{1-L}`), while binary coordinates satisfy tight bounds **`|\mathrm{Inf}_i(f^-) - \mathrm{Inf}_i(f^+)| ≤ 2^{-i} + 2^{1-L}`** and **`|\widehat{f^-}(S) + (-1)^{|S|} \widehat{f^+}(S)| ≤ 2^{1 - \min S} + 2^{1-L}`** (worst observed ratios `0.50, 0.60`).
3. **Refutation of Uniform `Inf_i(f_L) → 1/2` for `q = 3` (`Lemma Coal`, `[P][C]`):** Because synchronous orbit merges lock parity forever, `Inf_i(f_L) ≤ ℙ_x[T^t(x) ≠ T^t(x ⊕ 2^i) ∀ t ≤ L]`. For `3n + 1` (and `3n - 1`), a deepening low-bit coalescence boundary layer drives `Inf_0(f_L)` down from **`0.2295 → 0.2083 → 0.1972`** at `L = 20, 40, 60` (`P_merge(0) = 0.553 → 0.611`, vs `0.003–0.007` and random spectrum `I/L = 0.4994` on `5n + 1`), shifting Fourier weight to low degrees (`W^1` is `5.3×` random; `max |\widehat{f_L}| ≈ 2^{-0.2 L}` vs random `2^{-L/2}`, genuinely multiscale and non-parity).
4. **First-bit `w`-coordinate law & `TC^0` (`[P][C][R]`):** `Inf_{w_0}(F) = (q - 1)/(2q) + O(q 2^{-L})` (`0.333` for `q = 3`, `0.400` for `q = 5`), and `F(w) ∈` uniform `TC^0` (Hesse–Allender–Barrington), while `I(f_L) ≥ Ω(L)` is blocked by the two-point pair correlation `g(z + 3^k u) ≠ g(z + 3^k(u + 1))` (non-zero at low `i` for `q = 3`).

### Kill Gate (`S_L` & Boolean Analysis — `Test 94`, `[P][C]`)
At `L = 20`, `S_L(x) = 1[σ(x) ≤ L]` matches across `3n + 1` and `3n - 1` to `4 × 10^{-5}` (`I(S_{20}) = 0.57663` vs `0.57659`, `Inf_0 = 0.0521`, `Inf_{19} = 0.0051`, `F1`-blind), restates Terras/Everett `2^{-0.05 L}` (`F4`), and separates `5n + 1` only via drift sign (`F8`). KKL, Friedgut, Talagrand, LMN, and hypercontractivity give zero leverage on `NoCycles` or `NoDivergence`.

---

## 2. Mission 2 — Continent 67: `F1` Asymmetry Anatomy, `3n ± d` Census, `S`-Unit MITM, & Infinite-Ergodic `F6` Kill

### Part 2A — Quantitative `F1` Anatomy (`[P][C]`)
1. **Exact Poisson `E_±(K_0)` (`K ≤ 500`, `[C]`):** At critical `S`, `E_-(2) = 2.123` vs `E_+(2) = 1.731`. **`57%` of `E_-(2)`** comes purely from **`K = 2` (`|D| = 1`, `1.000`, Levi ben Gershon 1343)** and **`K = 7` (`|D| = 139`, `0.216`)** — explaining `{1}` vs `{1, 5, 17}` completely. At `X_0 ≥ 10^6` (hence `2^{71}`), both band expectations vanish identically for `K ≤ 500`.
2. **`3n ± d` Positive Primitive Cycle Census (`1 ≤ d ≤ 501`, `gcd(d, 6) = 1`, `x_{\min} ≤ 10^5`, `[C]`):**
   - `628` (`+d`, longest `K = 126, S = 200` on `3n + 439`) vs `269` (`-d`, longest `K = 44, S = 69` on `3n - 113`), with `897 / 897` satisfying `d ∣ D(K, S)`.
   - The `+d` raw excess is purely off-critical (`S ≈ 2K`, binomial entropy peak); restricted to critical `S` (`K ≥ 5`), `-d` leads `253` vs `137`, matching the **divisor-Poisson prediction `∑_{d ∣ D, d ≤ 501} N_{\mathrm{prim}} φ(d) / |D|`** on `K = 5..20` with zero residual sign bias: **`120.2` predicted vs `126` observed (`+`)** and **`212.7` predicted vs `218` observed (`-`)**.

### Part 2B — Exact `S`-Unit MITM (`3n + 1` Sign, `K = 31..50`, `[C]`)
Extending Wave 57 (`K ≤ 30`), exhaustive divisor-ordered MITM yields **new exact `b_{\min}(K, S+)`** (all `b = 1` excluded):
- `(31, 50)`: **`b_{\min} = 851 = 23 · 37`** (`log_D b = 0.1992`, `x_{\min} = 4,109`);
- `(32, 51)`: **`b_{\min} = 5,462,734,586,759`** (`0.8724`, anti-record);
- `(33, 53)`: **`b_{\min} = 118,901,334,075,361`** (`0.9059`, anti-record);
- `(34, 54)`: **`b_{\min} = 3,607`** (`0.2352`, `x_{\min} = 86,089`).

Targeted MITM (`M ≤ 2^{44}`) across `K = 35..50` verifies primitive witnesses (`b ≤ 7,231` at `K = 38`, `17,021` at `K = 41`), with **zero** new finds below `log_D b = 0.199` (nowhere near `δ_0 = 0.050044`) and **`0` counterexamples**.

### Part 2C — Infinite Ergodic Theory of `(ℕ, T)`: **`KILLED` (Exact `F6` Equivalence, `[P]`)**
For any `σ`-finite `T`-invariant measure `m` on `ℕ`, summing `m(x) = ∑_{T(y) = x} m(y)` over any cycle `C` forces `m(y) = 0` for all `y ∉ C` entering `C`, hence `m ≡ 0` on `Basin(C) \ C` by induction. Conversely, any divergent orbit `x_0` carries the nonzero `σ`-finite invariant measure `m = 1` on `{2^j x_0}_{j ≥ 1} ∪ {T^n x_0}_{n ≥ 0}`. Thus **`NoDivergence ⟺` every `σ`-finite `T`-invariant measure on `ℕ` is supported on cycles** — an exact `F6` circular equivalence (`3n - 1` and `5n + 1` obey the same).
