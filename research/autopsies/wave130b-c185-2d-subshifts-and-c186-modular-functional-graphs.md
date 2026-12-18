# Wave 130B Autopsy — Continent 185 (2D Spacetime Subshifts, Wang Tilings, Directional Entropy, & Haar Damage Coalescence) & Continent 186 (Deterministic Modular Functional Graphs & Exact Deviations from Flajolet–Odlyzko)

> **Status:** `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**. Both proposed global engines fail Gate 0 (**0 LOC Lean**, fast-kill per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Permanent theory **Stage-2 CERTIFIED WITH ERRATA** as Dossier #59 (Wave 155 cross-model referee: 0 F, `E1–E6`, `M1–M12`; 152,240,783 clean-room assertions + 587,235/587,235 census fields, 0 failures) in [`research/theorems/spacetime-subshifts-and-modular-functional-graphs.md`](../theorems/spacetime-subshifts-and-modular-functional-graphs.md).

**Reading key:** `[P]` = paper proof, `[C]` = bounded exact computation, `[R: source]` = imported result, `[H]` = open question or unproved hypothesis.

---

## 1. Gate 0 Kill & Adversarial Control Gauntlet (`Tests 212–213`)

1. **Continent 185 (`Test 212` — 2D Spacetime Subshifts, Wang Tilings, & Directional Entropy / Damage):**
   - **Kill (`[P][C]`):** No autonomous full-row digit CA implements the Collatz shortcut (`T(bn) \ne bT(n)` for even `b` and odd `n`; changing only the units bit alters arbitrarily high digits). Repeating a supported cycle causes zero strip-entropy proliferation; the unmarked translated bulk languages of `3+` and `3-` are **identical at all window sizes**; and the sparse `O(1+\log X)`-edit escape ray (`d \in \{1, 7\}` from `101`, `512` strict increases, `6, 6, 7` edits below `4096, 8191, 16384`) escapes via boundary-only perturbations while keeping interior carries finite-state. (The raw-digit CA kill re-derives Dossier #40 §147.1, same `2b^r` witness; Stage-2 `E2`.)
2. **Continent 186 (`Test 213` — Deterministic Modular Functional Graphs & Image Contraction):**
   - **Kill (`[P][C]`):** A stable cycle below a lift cutoff forces only its own vertices (no amplification to `\epsilon m` surviving vertices); changing `r` outgoing edges alters `k`-step images by at most `2kr` symmetric difference; the high swap `h = (4^{52}-1)/3, w = (4h-1)/3` preserves the **entire indegree vector** while planting a `2`-cycle above `2^{71}`; uniform all-depth contraction on `3-` coexists with its cycles `5, 17`; and Legendre parity already sends `1 \mapsto 1/2 \bmod p`.

---

## 2. Permanent Theory Banked (Candidate Dossier #59)

### Part I — Continent 185: 2D Subshifts, Minimal Wang Tiles, Directional Entropy, & Haar Coalescence

- **Exact Translated Bulk Languages & Strict Soficity (`§1`, `[P][C][R: Durand–Romashchenko–Shen]`):**
  - Exact rectangle-language formula `(1)–(2)` for arbitrary integer base `b` (`72/72` width `1..3`, height `2..4` sets cross-checked against independent column automata).
  - **Strict Soficity Theorem (`[P]`):** For all four integer maps (`3+, 3-, 3d5, 5+`) in bases `2, 3, 6` (and `10` for `5+`) and for binary `CF1`, the unmarked translated bulk closure `\Sigma_b` is **strictly sofic** (non-SFT by a direct **Two-Island Proof** using widely separated `2^{2R+4}` islands, while the ordinary branch+carry SFT covers `3\pm 1, 5+`). For `3d5`, the `c_s = 3` carry spike requires a non-SFT temporal compatibility guard `(4)`, proven 2D-sofic via Durand–Romashchenko–Shen (2010).
  - **Radix-Conversion Contrast (`[P]`):** Encoding the integer value of a binary `CF1` mask in ANY base `b` with an odd prime factor (`3, 6, 10`) produces the **entire 2D full `b`-shift** (area entropy `\log b`, infinite directional entropy on every nonzero vector).
- **Minimal Synchronous Wang Tile Sets & Color Symmetries (`§2`, `[P][C]`):**
  - Under the explicit synchronous single-row digit-edge contract, exact minimal `(vertical, horizontal, tile)` counts are: **`(6, 6, 36)`** for `3+, 3-` (bulk & quadrant), **`(6, 7, 42)`** bulk / **`(6, 8, 48)`** quadrant for `3d5`, **`(10, 8, 80)`** for `5+`, and **`(2, 4, 8)`** for `CF1`.
  - Digit complement is the unique nontrivial color symmetry of the ordinary integer bulk (`3\pm 1, 5+`), destroyed by the `3d5` spike, the quadrant boundary, and `CF1` (trivial symmetry).
- **Boyle–Lind Expansiveness & Exact Directional Entropy (`§3`, `[P][R: Boyle–Lind]`):**
  - For each **frozen** base-`2q` branch automorphism `F_e = M^e H` (`e \in \{0, 1\}`), exact directional entropy is `h_e(x, t) = \frac12(|A+B|+|A|+|B|)` (`A = -(t+x)\log 2, B = (et-x)\log q`), and the **nonexpansive lines form the entire closed interval `-t \le x \le et`** (not just the zero-Lyapunov ray, because the two terminating expansions of `b^{-N}` hide discrepancies across the whole cone!).
  - For the genuine **unmarked switched bulk**, **EVERY direction is nonexpansive** (commuting `01`/`10` branch swaps on isolated islands), yet directional entropy is strictly positive on every nonzero vector with exact closed form `(7)` (vertical rate **`\log(q+1)`** for all integer maps; exact formula `(8)` with vertical rate **`\log 4`** for binary `CF1`).
- **CA Propagation Speeds & Haar Bottom-Bit Coalescence Theorem (`§4`, `[P][C][R: Tisseur]`):**
  - Exact worst-case vs. fixed-cut a.s. left/right propagation speeds: `H, S, S+I` have `(1, 0)` in both; `MH` has worst-case `(1, 1)` vs. typical right front **`\log_{2q}(q/2)`**.
  - **Bottom-Bit Perturbation & Haar Coalescence (`[P]`):** Coupling `2U, 2U+1` (`U` Haar on `\mathbb{Z}_2`) creates immediate infinite XOR density `(1 - q^{-|D_t|})/2` at time `t` (no finite rightward speed). Yet for **`q = 3, d = \pm 1`, paired Haar trajectories coalesce in finite time almost surely** — a new proof (active-clock return `O(n^{-1/4})`, `s = 1/32` Lyapunov drift, finite-set hitting) of the `h = 1` case of Dossier #32's phase classification `p_{3,d}(h) = 1_{d\mid h}` (also Dossier #38 Thm 142.3; Stage-2 `E3`). For **`3d5` they almost surely never meet**; new here: XOR density oscillates between `\liminf 0` and `\limsup 1/2` with time average `1/2` a.s.

### Part II — Continent 186: Deterministic Modular Functional Graphs & Flajolet–Odlyzko Deviations

- **Exact 1-Step, `k`-Step, & Residue-Dependent Continuum Laws (`§§5–6`, `[P][C]`):**
  - Closed-form `1`-step image law `(10)` and `m`-independent `k`-step inclusion-exclusion formula `(11)` for canonical (`A`), centered (`S`), dyadic (`C`), and `1`-shifted (`U`) lifts.
  - **Refutes universal indegree `\le 2`:** On ramified moduli (`\gcd(q, m) > 1`), odd progressions repeat; for odd `m = 3M` (`3+`), exact indegrees are `(M-1, (3M+3)/2, 0, (M-1)/2)` (verified at `3^{12}` and `5^8`).
  - **Arithmetic Dependence & Oscillating 2-Step Limits (`[P][C]`):** Fixed-`k` image fraction `I_k/m` converges only on residue classes `m \bmod q^k` (error `O_{q,d,k}(1/m)`): for `3+`, `I_1/m \to 2/3` while **`I_2/m \to 5/9` (`m \equiv 2 \bmod 3`) vs. `19/36` (otherwise)** — oscillating even along powers of `2`!
  - **Uniform Contraction Theorem (`§6.3`, `[P]`):** On `[0, 1) \times \mathbb{Z}_q`, uniform volume loss gives `\sup_\mu M_k(\mu) \ll_q (1+k)^{-\alpha/(1-\alpha)}` (`\alpha = \log_2(1 + 2^{-\lceil\log_2 q\rceil})`, strengthened to exponential decay for `q = 3`), yielding **`|\operatorname{Per}(f_m)| \ll m^{1-\epsilon}`** (`q=3`) and **`m/(\log m)^{\alpha/(1-\alpha)}`** (`q=5`) (quantitative strengthening of Dossier #30 Cor 127.4, `o(N)`; Stage-2 `E4`).
- **Legendre-Parity `\mathbb{F}_p` Dichotomy & the `9/(2k)` Law (`§7`, `[P][C][R: Weil]`):**
  - Corrects the full-field polynomial degree to `p - 1` (nonzero offset at `0`). Proves exact `1`-step double-preimage formula **`4n_2 = p + \chi(q) - \chi(d) - \chi(-d/q)`** (`I_1/p = 3/4 + O(1/p)` — exact `O(1/p)`!) and exact `I_2` cubic-character trace `(16)`.
  - **Sharp `\chi(2)` Dichotomy (`[P][C]`):**
    - **`\chi(2) = +1`:** Squares permute in `(p-1)/(2o)` cycles of length `o = \operatorname{ord}_p 2`, giving `I_k/p = 1/2 + 2^{-k-1} + O((k+1)/\sqrt p)` and **`|\operatorname{Per}| = (p+1)/2 + O_q(p^{1-\log_q 2} + \sqrt p \log p)`**.
    - **`\chi(2) = -1`:** Weil's character-sum bound, applied to root tests proved distinct at **every** depth (over `\mathbb Q`, and modulo `p > 2|d|(2q)^{k+1}`; `[C]` corroboration: `4,180` distinct tests through depth 16), proves a **two-type inverse process** `(u_k, v_k)` whose survival fraction obeys **`I_k/p \sim 9/(2k)`** (strictly distinct from both Flajolet–Odlyzko `2/k` and the binary slot model `4/k`!) simultaneously for `k \to \infty, k = o(\sqrt{\log p})`, giving `|\operatorname{Per}| \ll p/\sqrt{\log p}`.
- **Exact `CF1` Truncated Tree & Exponential Contraction Rate (`§8`, `[P][C]`):**
  - Exact two fixed points `\{0, 1\}` (`\forall K \ge 1`), all `2^K - 1` nonzero masks reaching `1`, exact layer formula `(18)`, and exact supermultiplicative contraction rate `\lim_{k\to\infty, K\ge k} (I_k/2^K)^{1/k} = \frac12\sup_{j\ge 1} B_j^{1/j} \le 2^{\theta-1} < 1` (`H_2(\theta) = \theta`; certified lower bound `46197^{1/24}/2`).
- **Exact Census & Finite Random Benchmarks (`§§9–10`, `[P][C]`):**
  - Exact EGF formulas for all finite-`m` statistics of both uniform and `2`-slot random mappings (primes `m = 5..31`), and linear-time peeling census across **`17,795` exact functional graphs** (`A, S` for primes `5..4001`, `6p`, `3^1..3^{12}`, `5^1..5^8`, `2^1-1..2^{18}-1`; `B` for all primes `5..10000`; `C, U, S` for `2^1..2^{20}`), plus `485` independent small-graph checks.

---

## 3. Reproducibility & Verification Summary

- Verified under `(ulimit -v 240000 && timeout 12s ...)` in **~4.2 seconds** with zero repository/Lean modifications: frozen `Collatz/Statement.lean` SHA-256 matched, all `18` manifest files matched `SHA256SUMS`, C11 (`-std=c11 -O3 -Wall -Wextra -pedantic -Werror`) and Python verifiers regenerated all outputs (`17,795` graphs + `485` small-graph checks) byte-for-byte.
- **Stage-2 (Wave 155):** relocated replay passed (18/18 digests, 7/7 outputs byte-identical at `-O2` and `-O3`, 4/4 tamper checks detected); replay driver path hygiene corrected in the dossier (`E1`). Prior art per `E2–E5`: Dossiers #30, #32, #38, #40 (essential), #20, #50, #52, #55, #56, #57, #58 (controls/clock).
