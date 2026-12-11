# Wave 22B — Carry-Free Function-Field Collatz (`𝔽_2[t]`), Carry-Blindness Barrier & Quantitative Binary Carry-Forcing on Frozen `Collatz.iter`

**Owned Deliverables:**
- Lean 4 module: [`Collatz/Wave22/FunctionFieldCollatzAndCarryBarrier.lean`](../../Collatz/Wave22/FunctionFieldCollatzAndCarryBarrier.lean) (**66 public theorems**, zero `sorry` / `admit` / `native_decide` / custom `axiom`, zero warnings, 16.1s compile time, targeted Mathlib imports only)
- Python verification & census script: [`scripts/wave22_22b.py`](../../scripts/wave22_22b.py) (`0.44s` runtime, pure stdlib)

---

## Executive Summary

Wave 22B introduces a completely new algebraic control world — **carry-free polynomial Collatz over $\mathbb{F}_2[t]$** — and contrasts it quantitatively against **binary carry propagation on frozen `Collatz.iter`** in $\mathbb{N}$. Together, the two halves prove both a **structural barrier** (what carry-free axioms cannot rule out) and a **positive carry-forcing mechanism** (why the entire hardness of integer $3n + 1$ lives in binary carry propagation, especially MSB carries from adjacent `1`-bits):

1. **Deleting carries from $3n + 1$ collapses the entire Collatz conjecture to a theorem (`ff_collatz_conjecture`):** Over $\mathbb{F}_2[t]$, the exact carry-free $3n + 1$ map `ffStep` has **zero divergent orbits** AND **zero nontrivial cycles** — every nonzero $f \in \mathbb{F}_2[t]$ reaches $1$ in at most $\deg(f)(\deg(f)+3)/2$ steps (Hicks–Mullen–Yucas–Zavislak 2008), even though `ffStep` preserves the exact $X$-adic parity-vector bijection on all $2^k$ classes and the exact polynomial Böhm–Sontacchi cycle equation.
2. **Carry-Blindness Elimination Barrier (`carry_blindness_barrier`):** Staying purely inside carry-free $\mathbb{F}_2[t]$:
   - Perturbing only the odd-step constant $1 \mapsto b$ ($b(0) = 1$, e.g. $b = X^5 + X + 1$) gives `ffStepB b`, which **simultaneously** satisfies (i) exact $X$-adic parity-vector bijection on all $2^k$ classes, (ii) uniformly bounded degree / **zero divergent orbits**, (iii) exact polynomial Böhm–Sontacchi cycle equation $(X^S + (X+1)^K) f = b \cdot C_w$, AND (iv) **multiple distinct certified nontrivial primitive cycles** (periods $2, 3, 5$ with $K/S \in \{1/5, 1/2, 2/3\}$; plus $b = X^4+X^3+X^2+X+1$ with $K/S = 3/4$).
   - Keeping $b = 1$ and changing the multiplier to $X^2 + 1$ gives carry-free $5n + 1$ (`ffStep5`), where degree can grow by $+1$ per odd step (mimicking integer MSB-carry bit-length growth). Using **Freshman's Dream** $X^{2^m} + (X^2+1)^{2^{m-1}} = 1$ in characteristic $2$, we prove **`ffStep5_freshman_dream_cycles`**: **every** balanced parity vector of length $2^m$ and Hamming weight $2^{m-1}$ yields an exact $2^m$-periodic polynomial, producing **infinitely many primitive cycles of exact minimal period $2^m$ for every $m \ge 1$** (`ffStep5_infinitely_many_primitive_cycles`).
3. **Quantitative Binary Carry-Forcing directly on frozen `Collatz.iter`:**
   - **Exact closed-form carry split (`collatz_odd_carry_decomp`, `collatz_iter2_carry_decomp`):** On every odd $n$,
     $$\mathrm{Collatz.iter}\; 2\; n = \mathrm{clStep}(n) + \mathrm{oddCarry}(n), \qquad \mathrm{oddCarry}(n) := 2 \cdot (n \mathbin{\&} \lfloor n/2 \rfloor) + 1 \ge 1,$$
     with minimal carry $\mathrm{oddCarry}(n) = 1 \iff (n \mathbin{\&} \lfloor n/2 \rfloor) = 0$ (no adjacent `1`-bits).
   - **Exact Bit-Length / MSB-Carry Conservation Law (`collatz_bitLen_msb_carry_conservation`):** For every $n \ge 1$ and $T \in \mathbb{N}$,
     $$\mathrm{bitLen}(\mathrm{Collatz.iter}\; T\; n) + \mathrm{evenCount}(T, n) = \mathrm{bitLen}(n) + \mathrm{oddCount}(T, n) + \mathrm{msbCarryCount}(T, n),$$
     implying $\mathrm{bitLen}(\mathrm{Collatz.iter}\; T\; n) \le \mathrm{bitLen}(n) + \mathrm{msbCarryCount}(T, n) + 1$ (every bit of height growth costs at least one MSB-carry step).
   - **Universal `1/3` MSB-Carry Rate (`collatz_universal_msb_carry_rate`):** Two consecutive odd steps without an extra even step cannot both avoid MSB carry (`collatz_no_consecutive_non_msb_odd`); a 4-state potential `carryPot ∈ {0,1,2}` proves
     $$\mathrm{oddCount}(T, n) + \mathrm{bitLen}(\mathrm{Collatz.iter}\; T\; n) \le 3 \cdot \mathrm{msbCarryCount}(T, n) + \mathrm{bitLen}(n) + 2 \qquad (\forall n \ge 1,\; \forall T).$$
   - **Divergent-Orbit Carry-Forcing (`collatz_divergent_msb_carry_forcing`):** Every orbit hits an MSB-carry step (`collatz_every_orbit_hits_msb_carry`); any divergent orbit has unbounded MSB-carry steps, at least $1/3$ MSB-carry odd-step density at every record peak, and **every** MSB-carry step along it must have adjacent `1`-bits ($\mathrm{oddCarry}(x) \ge 3$).
   - **Nontrivial Cycle Carry-Obstruction (`collatz_cycle_msb_carry_exact`, `collatz_nontrivial_cycle_carry_obstruction`):** On ANY cycle of frozen `Collatz.iter` ($n \ge 1, T \ge 1$), $\mathrm{msbCarryCount} = S - K$ and $31 K < 53 \cdot \mathrm{msbCarryCount}$ ($> 58.49\%$ of odd steps are MSB-carry steps, via $2^{84} < 3^{53}$). On ANY **nontrivial** cycle (avoiding $1$), **every** MSB-carry step must have adjacent `1`-bits ($\mathrm{oddCarry}(x) \ge 3$) — eliminating all sparse/minimal-carry nontrivial cycles and forcing $31 K < 53 \cdot \mathrm{nonSparseOddCount}$ and $115 K < 53 \cdot \mathrm{totalOddCarry}$ (average carry $> 115/53 \approx 2.17$).

---

## 1. Exact Carry-Free `𝔽_2[t]` Model & Bit-Vector Isomorphism

For any `a b : Polynomial (ZMod 2)`, we define the general carry-free compressed Collatz step:
$$\mathrm{ffStepAB}(a, b, f) := \begin{cases} f.\mathrm{divX} & \text{if } f.\mathrm{coeff}\; 0 = 0, \\ (a \cdot f + b).\mathrm{divX} & \text{if } f.\mathrm{coeff}\; 0 \ne 0. \end{cases}$$
The three key specializations are:
- **Exact carry-free $3n + 1$:** `ffStep = ffStepAB (X + 1) 1` (odd branch simplifies to `f + f.divX`).
- **Carry-free $3n + b$:** `ffStepB b = ffStepAB (X + 1) b` (for $b.\mathrm{coeff}\; 0 = 1$).
- **Carry-free $5n + 1$:** `ffStep5 = ffStepAB (X^2 + 1) 1`.

Via the explicit equivalence `natEquivF2Poly : ℕ ≃ Polynomial (ZMod 2)` (`natToF2Poly` / `f2PolyToNat`), bit-vector XOR equals polynomial addition in $\mathbb{F}_2[t]$ (`natToF2Poly_xor`), multiplication by `2` equals multiplication by `X` (`natToF2Poly_two_mul`), and:
- `natToF2Poly_clStep` / `ffStep_bitvector_isomorphism`: exact equivariance between `ffStep` and `clStep n = if n % 2 = 0 then n / 2 else ((n ^^^ (2 * n)) ^^^ 1) / 2` (with `clStep n = n ^^^ (n / 2)` on odd $n$).
- `natToF2Poly_clStepB` and `natToF2Poly_clStep5`: exact equivariance for `clStepB b` and `clStep5`.

---

## 2. Global Dynamics of `ffStep`, Parity Bijection & Böhm–Sontacchi Identity

1. **Zero Divergence (`ffStep_natDegree_le`, `ff_no_divergent_orbit`):** `(ffStep f).natDegree ≤ f.natDegree` for all $f$; by pigeonhole on `Fin (2 ^ (deg f + 1))`, every orbit is eventually periodic.
2. **Complete $\mathbb{F}_2[t]$ Collatz Conjecture (`ff_collatz_conjecture`, `ff_no_nontrivial_cycle`):**
   - On odd $f$, `ffStep f + 1 = (X + 1) * (f + 1).divX` (`ffStep_odd_add_one`), so the lowest nonzero coefficient position $m \in [1, \deg f]$ of $f + 1$ strictly decrements by $1$ per odd step (`ffIter_odd_countdown`), forcing an even polynomial after exactly $m$ steps and a strict degree drop $\deg \mapsto \deg - 1$ on step $m + 1$.
   - Summing $1 + \dots + (\deg f + 1)$ gives $\exists k \le \frac{\deg(f)(\deg(f)+3)}{2},\; \mathrm{ffIter}\; k\; f = 1$ for every $f \ne 0$, and zero nontrivial cycles.
   - Exhaustive Python census up to degree $16$ ($n < 131072$, `scripts/wave22_22b.py`) confirms `[1]` is the unique cycle and tabulates worst-case stopping times (e.g. deg $12$: max $35 \le 90$).
3. **Unified $X$-Adic Parity Bijection (`ffParityVec_eq_iff_coeff_eq`, `ffAB_parity_bijection`):**
   For **every** $a, b \in \mathbb{F}_2[t]$ with $a(0) = 1$ and **every** $k \in \mathbb{N}$, two polynomials have identical $k$-step parity vectors iff their first $k$ coefficients agree, inducing a bijection `Fin (2 ^ k) ≃ (Fin k → ZMod 2)` (instantiated for `ffStep`, `ffStepB b`, and `ffStep5`).
4. **Unified Böhm–Sontacchi Cycle Equation (`ffAB_affine_iter`, `ffAB_cycle_equation`):**
   For every $a, b$ with $a(0) = b(0) = 1$, $X^k \cdot \mathrm{ffIterAB}(a, b, k, f) = a^K \cdot f + b \cdot C_w(a, k, f)$, so any $S$-step cycle satisfies $(X^S + a^K) \cdot f = b \cdot C_w$.

---

## 3. The Carry-Blindness Barrier & Freshman's-Dream Infinite Cycles in `ffStep5`

### 3.1 Zero-Divergence Nontrivial Cycles (`ffStepB b`)
For every odd $b$, `(ffStepB b f).natDegree ≤ max f.natDegree b.natDegree` (`ffStepB_no_divergent_orbit`), so divergence is still impossible. Yet `ffStepB_certified_nontrivial_cycles` certifies nontrivial primitive cycles directly on `Polynomial (ZMod 2)`:

| Odd constant $b$ | Polynomial $b(t)$ | Period $S$ | Odd count $K$ | Ratio $K/S$ | Primitive orbit (bit-vector) |
|---:|---|---:|---:|---:|---|
| 13 | $t^3 + t^2 + 1$ | 3 | 2 | $2/3$ | `[1, 7, 2]` |
| 31 | $t^4 + t^3 + t^2 + t + 1$ | 4 | 3 | $3/4$ | `[1, 14, 7, 11]` |
| 35 | $t^5 + t + 1$ | 2 | 1 | $1/2$ | `[13, 26]` |
| 35 | $t^5 + t + 1$ | 3 | 2 | $2/3$ | `[7, 21, 14]` |
| 35 | $t^5 + t + 1$ | 5 | 1 | $1/5$ | `[1, 16, 8, 4, 2]` |

### 3.2 Carry-Free $5n + 1$ (`ffStep5`) & Freshman's-Dream Infinite Cycle Family
In `ffStep5`, `(ffStep5 f).natDegree ≤ f.natDegree + 1` (`ffStep5_natDegree_le`), with concrete degree growth from $t^3 + 1$ (deg $3 \to 25$ in $30$ steps) and certified primitive cycles of periods $2, 4, 8, 8$ (`ffStep5_degree_growth_and_certified_cycles`).

Because characteristic $2$ satisfies **Freshman's Dream** (`poly_add_pow_two_pow`, `ff5_freshman_dream_unit`):
$$X^{2^m} + (X^2 + 1)^{2^{m-1}} = 1 \qquad (\forall m \ge 1),$$
the Böhm–Sontacchi denominator at $(S, K) = (2^m, 2^{m-1})$ is a **unit** ($1$)! Combining this with `ff5_parity_bijection` and `ffAB_affine_iter` proves:
- **`ffStep5_freshman_dream_cycles`:** Every parity vector $w : \mathrm{Fin}(2^m) \to \mathbb{Z}/2\mathbb{Z}$ of Hamming weight $2^{m-1}$ is realized by an exact $2^m$-periodic polynomial $f_w = C_w$ under `ffStep5` (verified exhaustively in Python for $m = 1, 2, 3, 4$: $2/2$, $6/6$, $70/70$, $12870/12870$ words, yielding $1, 2, 10, 810$ distinct cycles).
- **`ffStep5_infinitely_many_primitive_cycles`:** Taking the balanced step-function word $w_m = 1^{2^{m-1}} 0^{2^{m-1}}$ produces a primitive cycle of **exact minimal period $2^m$** for every $m \ge 1$.

Together, these results are packaged in **`carry_blindness_barrier`**: no argument relying solely on $2$-adic / $X$-adic parity bijection, uniform degree/height boundedness, or the linear Böhm–Sontacchi cycle equation can rule out nontrivial cycles without invoking the non-carry-free arithmetic of integer carries.

---

## 4. Quantitative Binary Carry-Forcing on Frozen `Collatz.iter`

Every theorem in Section 4 applies directly to frozen `Collatz.step` and `Collatz.iter` (`Collatz/Statement.lean`):

| Theorem | Exact Statement (on frozen `Collatz.iter`, $n \ge 1$) | Significance |
|---|---|---|
| `collatz_odd_carry_decomp` | $n \equiv 1 \pmod 2 \implies \mathrm{step}\; n = \mathrm{clOdd}\; n + 2 \cdot \mathrm{oddCarry}\; n$ | Exact split into $\mathbb{F}_2[t]$ step + binary carry |
| `collatz_iter2_carry_decomp` | $n \equiv 1 \pmod 2 \implies \mathrm{iter}\; 2\; n = \mathrm{clStep}\; n + \mathrm{oddCarry}\; n$ | $\mathrm{oddCarry}(n) = 2(n \mathbin{\&} \lfloor n/2 \rfloor) + 1 \ge 1$ |
| `sparse_msb_carry_reaches_one` | $\mathrm{oddCarry}(n) = 1 \wedge \mathrm{isMsbCarryStep}(n) \implies \mathrm{iter}(\mathrm{bitLen}\; n + 2, n) = 1$ | Sparse odd MSB-carry hits $2^{d+1}$ and collapses to $1$ |
| `collatz_bitLen_msb_carry_conservation` | $\mathrm{bitLen}(\mathrm{iter}\; T\; n) + S = \mathrm{bitLen}(n) + K + M$ | Exact telescoping conservation law (zero error) |
| `collatz_bitLen_le_add_msbCarry` | $\mathrm{bitLen}(\mathrm{iter}\; T\; n) \le \mathrm{bitLen}(n) + M + 1$ | Each bit of height growth costs $\ge 1$ MSB carry |
| `collatz_universal_msb_carry_rate` | $K + \mathrm{bitLen}(\mathrm{iter}\; T\; n) \le 3 M + \mathrm{bitLen}(n) + 2$ | Universal $\ge 1/3$ MSB-carry rate at every record peak |
| `collatz_every_orbit_hits_msb_carry` | $\forall n \ge 1,\; \exists T,\; \mathrm{isMsbCarryStep}(\mathrm{iter}\; T\; n)$ | No positive orbit can avoid MSB carries forever |
| `collatz_divergent_msb_carry_forcing` | Divergent $\implies M \to \infty$, rate $\ge 1/3$ at peaks, all MSB steps have $\mathrm{oddCarry} \ge 3$ | Quantitative carry forcing for divergent orbits |
| `collatz_cycle_msb_carry_exact` | Cycle ($T \ge 1$) $\implies M = S - K$ and $31 K < 53 M$ | $> 58.49\%$ of cycle odd steps are MSB-carry steps |
| `collatz_nontrivial_cycle_carry_obstruction` | Nontrivial cycle $\implies$ all MSB steps have $\mathrm{oddCarry} \ge 3$, $31 K < 53 N_{\ge 3}$, $115 K < 53 \sum \mathrm{oddCarry}$ | Eliminates sparse/minimal-carry cycles; avg carry $> 115/53 \approx 2.17$ |

---

## 5. Verification & Axiom Audit

- **Lean compile command:** `systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 lake env lean Collatz/Wave22/FunctionFieldCollatzAndCarryBarrier.lean`
- **Result:** Exit code `0`, wall time `16.1s`, **0 errors, 0 warnings**, **0** `sorry` / `admit` / `native_decide` / custom `axiom`.
- **Axiom audit:** All **66 / 66** public theorems have explicit `#print axioms` declarations and depend strictly on subsets of `[propext, Classical.choice, Quot.sound]`.
- **Python verification:** `python3 scripts/wave22_22b.py` passes all checks in `0.44s`.
