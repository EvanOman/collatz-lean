# Wave 22D — Unconditional Smooth-Denominator & All-`K` Prime-Power Exclusion via T19 + T20 + 2D `p`-Adic Gauss Lattice Reduction

**Owned Deliverables:**
- Lean 4 module: [`Collatz/Wave22/UnconditionalSmoothDenominatorExclusion.lean`](../../Collatz/Wave22/UnconditionalSmoothDenominatorExclusion.lean) (**14 public theorems**, zero `sorry` / `admit` / `native_decide` / custom `axiom`, zero compiler warnings, targeted imports only)
- Python certificate generator & audit script: [`scripts/wave22_22d.py`](../../scripts/wave22_22d.py) (`0.065s` runtime, pure stdlib)

---

## Executive Summary

Theory T19 (`PadicLinearFormsAndPrimePowerDens.lean`) unconditionally excluded $5/8$ of all prime residue classes modulo $24$ for prime-power Collatz denominators $2^S - 3^K = p^e$, leaving the three surviving residue classes $p \equiv 5, 13, 23 \pmod{24}$ open. Theory T20 (`PadicBakerAndInterpolation.lean`) closed all primes $p \ge 5$ and every finite prime set $P$ **asymptotically**, above effective cutoffs $S \ge \mathrm{smoothCutoff}(P)$ (e.g., $S \ge 23{,}122{,}979$ for $P = \{5, 7, 11, 13, 17, 19, 23\}$ and $S \ge 1{,}746{,}739 / 514{,}616 / 1{,}177{,}352$ for $p = 5, 13, 23$).

Wave 22D **closes the entire finite-`K` gap below T20's cutoffs** using a **shard-free, pure-algebra 2D Gauss-reduced `p`-adic lattice short-vector lower bound** across all **167 odd primes $5 \le p \le 1009$** (all strictly below the first Wieferich prime $1093$), establishing **100% unconditionally (ALL $K \ge 1$, ZERO `RawFloor`, ZERO external axioms)** directly on frozen `Collatz.iter`:

1. **Unconditional Largest Prime Factor Floor `P^+(2^S - 3^K) ≥ 1013` (`collatz_cycle_den_largest_prime_ge_1013`):**
   Every nontrivial cycle of frozen `Collatz.iter` (`IsNontrivialFrozenCycle n L`) has denominator $D = 2^S - 3^K$ ($S = \mathrm{evenCount}\; L\; n$, $K = \mathrm{oddCount}\; L\; n$) divisible by some prime **$q \ge 1013 > 1000$** (with named corollaries `collatz_cycle_den_largest_prime_ge_29` and `collatz_cycle_den_largest_prime_ge_139`, strictly surpassing $3n - 1$'s prime cycle denominator $3^7 - 2^{11} = 139$ by $> 7.28\times$).
2. **Unconditional `23`-Smooth & `1009`-Smooth Denominator Exclusion (`collatz_cycle_den_not_23_smooth`, `collatz_cycle_den_not_1009_smooth`):**
   NO nontrivial cycle of frozen `Collatz.iter` can have a $P$-smooth denominator $2^S - 3^K$ for ANY finite set $P$ of primes $< 1013$ — in particular neither $\{2, 3, 5, 7, 11, 13, 17, 19, 23\}$-smooth nor $\{2, 3, \dots, 1009\}$-smooth.
3. **100% All-`K` Prime-Power Exclusion (`collatz_cycle_den_not_prime_pow_all_le_1009_and_mod24`):**
   NO nontrivial cycle of frozen `Collatz.iter` can have denominator $2^S - 3^K = m^e$ for ANY $m \le 1012$ and ANY $e \in \mathbb{N}$ — completely conquering ALL 169 primes $p \le 1009$ (including T19's stubborn $\{5, 13, 23\} \bmod 24$ classes at $p = 5, 13, 23$ and eliminating T20's $K \ge K_0$ threshold completely!), together with T19's unconditional $5/8$ mod-24 exclusion ($p \bmod 24 \notin \{5, 13, 23\}$) for ALL primes $p$ (including $p \ge 1013$), non-square exclusion, and even prime-power exclusion.
4. **Universal Böhm–Sontacchi Form (`collatz_bohm_sontacchi_unconditional_smooth_and_prime_pow_exclusion`):**
   Every odd $n > 1$ and EVERY Böhm–Sontacchi realization $(2^S - 3^K) \cdot n = \mathrm{bohmNum}\; K\; d$ satisfies $K \ge 190{,}537$, $S \ge 301{,}994$, $S < 2 K$, $P^+(2^S - 3^K) \ge 1013$, non-$1009$-smoothness, and all prime-power exclusions.
5. **Pure Diophantine All-`(K, S)` Non-Resonance (`diophantine_largest_prime_ge_1013_of_K_ge_12000`, `diophantine_not_smooth_and_not_prime_pow_le_1009`):**
   For EVERY $K \ge 12{,}000$ (hence every $K \ge 190{,}537$) and EVERY $S \in \mathbb{N}$ with $3^K < 2^S$ (requiring **no upper bound** on $S$!), $2^S - 3^K$ has a prime divisor $q \ge 1013$, is not $P$-smooth for any $P \subset \{p \text{ prime} : p < 1013\}$, and satisfies $2^S - 3^K \ne m^e$ for all $m \le 1012, e \in \mathbb{N}$.

---

## 1. Proof Architecture: Closing the Finite-`K` Gap with Zero Shards

Let $P = \{5, 7, 11, \dots, 1009\}$ ($|P| = 167$ odd primes). T20's effective cutoff evaluates to:
- $\mathrm{smoothWeight}(P) = 126{,}737{,}754{,}244$,
- $\lfloor \log_5(\mathrm{smoothWeight}(P) + 20) \rfloor = 15$, $m_1 = 38$,
- $S_0 = \mathrm{smoothCutoff}(P) = 183{,}009{,}317{,}129{,}723$ ($48$ bits),
- $B_{\mathrm{sq}} = 2 S_0^2 = 66{,}984{,}820{,}312{,}575{,}048{,}550{,}420{,}113{,}458$ ($96$ bits).

For any $(S, K)$ with $K \ge 12{,}000$ and $3^K < 2^S$, the proof splits cleanly at $S_0$:

### Regime 1: Large $S \ge S_0$ (T20 Non-Archimedean `p`-Adic Baker)
Immediate from `Collatz.Theory.PadicBakerAndInterpolation.collatz_den_not_smooth_large`: $2^S - 3^K$ is NOT $P$-smooth.

### Regime 2: Medium $S < S_0$ (2D `p`-Adic Gauss Lattice Obstruction + T13 Archimedean Lower Bound)
Since $3^K < 2^S$ implies $K < S < S_0$, we have $K^2 + S^2 \le 2 S_0^2 = B_{\mathrm{sq}}$.

For each prime $p \in P$:
1. Let $m = \mathrm{lcm}(\mathrm{ord}_p(2), \mathrm{ord}_p(3)) \mid (p - 1)$. Pick minimal $e \ge 2$ such that $M = p^{e-1}$ beats $B_{\mathrm{sq}}$ after 2D Gauss reduction (for $p \in [5, 1009]$, $e \in [11, 44]$ and $p^e$ has at most $119$ bits).
2. Compute reduced residues $a \equiv 2^m \pmod{p^e}$ and $b \equiv 3^m \pmod{p^e}$, verified inside Lean's kernel via fuel-bounded binary modular exponentiation `modPowOpt` (soundness: `modPowOpt_sound`).
3. Every prime $p \le 1009 < 1093$ is non-Wieferich: $a \equiv 1 \pmod p$ and $p^2 \nmid (a - 1)$, so $v_p(a - 1) = 1$.
4. Compute the exact $p$-adic discrete logarithm $\alpha \in [0, p^{e-1})$ satisfying $a^\alpha \equiv b \pmod{p^e}$ (equivalent to $\alpha \equiv \log_p(3^m) / \log_p(2^m) \pmod{p^{e-1}}$ from T19, cross-checked against T19's truncated log series in `scripts/wave22_22d.py`).
5. **LTE Reduction (`primeCert_excludes_prime_pow_dvd`):** If $p^e \mid (2^S - 3^K)$, raising both sides to $m$ yields $a^S \equiv b^K \equiv a^{\alpha K} \pmod{p^e}$, hence $a^{|S - \alpha K|} \equiv 1 \pmod{p^e}$. By T1's `lte_odd_prime_sub` and $v_p(a - 1) = 1$,
   $$v_p(a^d - 1) = 1 + v_p(d) \ge e \implies M = p^{e-1} \mid (S - \alpha K).$$
6. **Pure-Algebra 2D Gauss Lattice Short-Vector Bound (`lattice_short_vector_lower_bound`):**
   Given a Gauss-reduced basis $v_1 = (x_1, y_1), v_2 = (x_2, y_2)$ with $x_1 y_2 - x_2 y_1 = M$ and $y_i \equiv \alpha x_i \pmod M$, every lattice point $(K, S)$ writes as $(K, S) = u v_1 + w v_2$ ($u, w \in \mathbb{Z}$), and Lagrange's identity gives:
   $$A (K^2 + S^2) = (A u + B w)^2 + M^2 w^2, \qquad A = x_1^2 + y_1^2,\; B = x_1 x_2 + y_1 y_2.$$
   - If $w = 0$ (so $u \ne 0$), $K^2 + S^2 = A u^2 \ge A > B_{\mathrm{sq}}$.
   - If $w \ne 0$, $A (K^2 + S^2) \ge M^2 w^2 \ge M^2 > A B_{\mathrm{sq}}$, so $K^2 + S^2 > B_{\mathrm{sq}}$.

   Both cases contradict $K^2 + S^2 \le B_{\mathrm{sq}}$, proving $\neg (p^e \mid 2^S - 3^K)$ and hence $v_p(2^S - 3^K) \le e - 1$ for every $p \in P$!
7. **Product vs. Archimedean Contradiction:** If $D = 2^S - 3^K$ were $P$-smooth, then
   $$D = \prod_{p \in P} p^{v_p(D)} \le \prod_{p \in P} p^{e_p - 1} \le 3^{\sum_{p \in P} (\lfloor \log_3 p \rfloor + 1)(e_p - 1)} \le 3^{11{,}912}.$$
   Yet by T20's `collatz_den_archimedean_lower_bound` ($3^K \le K^9 D$) and `pow9_lt_three_pow_from_12000` ($(12{,}000 + m)^9 < 3^{88 + m}$), every $K \ge 12{,}000$ satisfies $D > 3^{11{,}912}$ — contradiction!

### Regime 3: Small $K < 190{,}537$ on Frozen `Collatz.iter`
Already unconditionally excluded on frozen `Collatz.iter` by Wave 19G's `unconditional_frozen_cycle_length_ge_492531` ($K \ge 190{,}537$, $S \ge 301{,}994$, zero `RawFloor`). Since $190{,}537 \ge 12{,}000$ (with a $16\times$ exponent margin: $190{,}000$ vs. $11{,}912$), ALL $K \ge 1$ on frozen `Collatz.iter` are covered with zero gap!

---

## 2. Sample Verified Certificates (`scripts/wave22_22d.py`)

All 167 certificates ($5 \le p \le 1009$) are generated and independently verified in `0.065s` by `scripts/wave22_22d.py`, and kernel-verified by a single `decide` call (`primeCerts1009_verified`) in Lean:

| Prime $p$ | $p \bmod 24$ | $m$ | $e$ | $\min(A, M^2/A) / B_{\mathrm{sq}}$ | Gauss short vector $v_1 = (x_1, y_1)$ |
|---:|---:|---:|---:|---:|:---|
| `5` | `5` | `4` | `44` | `10.96×` | `(-792083063009347, 326305615680121)` |
| `7` | `7` | `6` | `37` | `11.22×` | `(-321404070159221, -805221870447309)` |
| `11` | `11` | `10` | `30` | `22.79×` | `(-151231254984743, -1275053439233893)` |
| `13` | `13` | `12` | `28` | `11.79×` | `(-702994311888108, 543337553254675)` |
| `17` | `17` | `16` | `25` | `2.65×` | `(186494013867851, 377728559115796)` |
| `19` | `19` | `18` | `25` | `4.00×` | `(-481179440787838, 190226566393701)` |
| `23` | `23` | `11` | `23` | `1.21×` | `(-253318523421141, 129779670945173)` |
| `137` | `17` | `136` | `15` | `11.61×` | `(342413917319998, 812542007877607)` |
| `139` | `19` | `138` | `15` | `5.01×` | `(-342036187037850, -467849298565633)` |
| `509` | `5` | `508` | `12` | `5.33×` | `(512009716540129, 308243530691263)` |
| `1009` | `1` | `504` | `11` | `11.44×` | `(256975157711087, -836856813331081)` |

---

## 3. Honest Red-Team Analysis & `3n - 1` Control

`wave22d_red_team_three_n_minus_one_control` formally establishes the exact boundary of what `p`-adic smooth-denominator exclusion proves and does not prove:

- **What is proved unconditionally:** Every nontrivial cycle of frozen `Collatz.iter` has denominator $2^S - 3^K$ with largest prime factor $P^+(2^S - 3^K) \ge 1013$ (exceeding $3n - 1$'s actual prime cycle denominator $3^7 - 2^{11} = 139$ at $n = 17$, and excluding $139^e$ and $139$-smooth denominators completely), is never $1009$-smooth, is never $m^e$ for any $m \le 1012$, and is never $p^e$ for any prime $p$ with $p \bmod 24 \notin \{5, 13, 23\}$.
- **Sign-blindness:** The 2D `p`-adic lattice obstruction obeys the exact sign symmetry $(p : \mathbb{Z})^e \mid (3^K - 2^S) \iff (p : \mathbb{Z})^e \mid (2^S - 3^K)$. It excludes `3n - 1`'s $n = 17$ cycle ($K = 7$) on $3n + 1$ only because Wave 19G already forces $K \ge 190{,}537$ on $3n + 1$, whereas $3n - 1$ admits tiny-$K$ cycles ($K = 2, 7$).
- **Open frontier:** Excluding bounded-support ($P$-smooth) and fixed-base prime-power denominators does NOT exclude single large primes $q \ge 1013$ (in particular $q \equiv 5, 13, 23 \pmod{24}$) or composite denominators whose factorization spreads across distinct large primes $\ge 1013$.

---

## 4. Verification & Axiom Audit

- Every one of the **14 public theorems** in `Collatz/Wave22/UnconditionalSmoothDenominatorExclusion.lean` was audited via `#print axioms` and depends strictly on `[propext, Classical.choice, Quot.sound]`.
- Zero `sorry`, `admit`, `native_decide`, custom `axiom`, or compiler warnings.
- Verified with `systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 lake env lean Collatz/Wave22/UnconditionalSmoothDenominatorExclusion.lean`.
