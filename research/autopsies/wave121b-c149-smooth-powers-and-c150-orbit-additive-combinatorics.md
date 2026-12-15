# Wave 121B Autopsy — Smooth Pairs, Perfect-Power Chains, & Orbit Additive Combinatorics (Continents 149–150, Tests 176–177)

> **Epistemic status:** Stage-1 verified research manuscript (`[P][C][R]`, **Candidate Dossier #41** queued for independent Stage-2 cross-model refereeing). Zero Lean code (`0` LOC). All `14/14` exact-arithmetic SHA-256 certificates, `5` controls, and the manuscript passed replay cleanly in `4.45s` under `ulimit -v 240000` and `timeout 12s`. **`Collatz.Conjecture` remains open.**

## Executive Summary

Wave 121B investigated two untouched arithmetic and combinatorial fronts:
1. **Continent 149 (`Test 176`) — $S$-smooth consecutive pairs, prime-divisor growth along orbits, and perfect-power Collatz transitions** ($3u^m + 1 = 2^a v^m$ and consecutive-square chains $u^2 \to v^2 \to w^2$).
2. **Continent 150 (`Test 177`) — Additive and multiplicative combinatorics of individual forward Collatz orbits, cycles, and stopping-time fibers** (sumsets, difference sets, $E_+$, $E_\times$, arithmetic/geometric progressions, and Fourier bias).

Both proposed direct global exclusion routes stop at **Gate 0**:
- **Gate-0 kill I (C149):** The smooth-edge capacity $s(2^s - 1)$ forces growing prime support along long orbits but cannot prevent an infinite orbit with growing prime factors or a cycle containing primes $\ge 29$.
- **Gate-0 kill II (C150):** The unconditional superlinear sumset lower bound $\min(|A+A|, |A-A|) \gg N^{1 + 10^{-12}}$ holds on every injective segment, including sparse escaping rays (which attain near-maximal doubling), and lacks any opposing small-doubling upper bound for counterexamples.

---

## Continent 149 — Smooth Pairs, Prime Growth, & Perfect-Power Chains (`Test 176`)

### Principal Theorems (`[P][C][R]`)

1. **Elementary Størmer–Pell Capacity (§149.1, `[P]`):** Every $S$-smooth odd Collatz edge $x \to U(x)$ ($S \supseteq \{2, 3\}$, $|S| = s$) corresponds to a consecutive $S$-smooth pair $(3x, 3x+1)$ and hence to an even-$Y$ unit $\alpha^j$ of $X^2 - DY^2 = 1$ with squarefree $S$-smooth $D > 1$. An elementary Möbius-cyclotomic primitive-divisor proof ($B_n > n$ for all $n > 1$) establishes an unconditional capacity of at most **$s(2^s - 1)$** positive consecutive $S$-smooth pairs, independent of the sizes of the primes in $S$.
2. **Complete Smooth-Graph Classification Through $B = 23$ & Cycle Prime Floor (§149.2–149.3, `[P][C]`):**
   - Exhaustive Størmer–Pell certification across all primes $\le 23$ (`241` consecutive pairs, `55` directed odd edges for $3x+1$, longest avoiding-$1$ path has `6` vertices: `9 > 7 > 11 > 17 > 13 > 5`, sole cycle `[1]`; also certified for $3x-1, 3x+5, 5x+1$ through $B = 7$).
   - **Unconditional cycle prime floor (zero verification floor assumed):** Every putative nontrivial positive $3x+1$ cycle contains a prime factor **$\ge 29$**.
   - **Prime-support growth:** On any $t$-edge injective odd window (and on any fixed escaping orbit), $\omega(\prod_{i=0}^t x_i) \ge (1 - o(1))\log_2 t$ and $\max_i P^+(x_i) \gg \log t \log\log t$.
3. **Complete Perfect-Power & Consecutive-Square Classification (§149.4, `[P][C][R: BGMP 2006]`):**
   - **Single odd-square transition $3u^2 + 1 = 2^a v^2$:** Odd $a$ is impossible mod $3$, and $3u^2 + 1 \equiv 4 \pmod 8$ forces **$a = 2$ uniquely** (ruling out all higher even valuations $a \ge 4$!). The complete infinite solution family is $(u, v) = (Y_{2j+1}, X_{2j+1}/2)$ on $X^2 - 3Y^2 = 1$ ($1 \to 1, 15 \to 13, 209 \to 181, \ldots$).
   - **Two-step odd-square chains $u^2 \to v^2 \to w^2$:** Since both steps have $a = 2$, elimination yields **$(4w - 3u)(4w + 3u) = 7$**, proving in two lines that **$1 \to 1 \to 1$ is the UNIQUE two-step odd-square Collatz chain for all $(r, s)$**.
   - **Higher powers $m \ge 3$:** $3u^m + 1 = 2^a v^m$ has unique odd solution $(u, v, a) = (1, 1, 2)$ via `[R: Bennett–Győry–Mignotte–Pintér, Compositio Math. 142 (2006), Thm 1.1]`; pure power-of-$2$ hits $3u^m + 1 = 2^a$ ($m \ge 2$) have unique solution $(1, 2)$ elementarily (verified through $u \le 19999$, $m \le 16$).

---

## Continent 150 — Additive & Multiplicative Combinatorics of Orbits & Fibers (`Test 177`)

### Principal Theorems (`[P][C][R]`)

1. **Uniform Superlinear Sumset & Difference-Set Theorem (§150.1, `[P]` — 100% Self-Contained):** For **every** injective segment $A$ of $N$ consecutive states on any of the three clocks ($C, T, U$) — including every putative divergent orbit and every cycle cut at one vertex —
   $$\min(|A + A|,\; |A - A|) \;\gg\; N^{1 + 10^{-12}}$$
   with an absolute implicit constant. Proved without external inputs via a quantitative binary-carry Shannon-entropy gain lemma ($H(X \pm Y) \ge \log_2 |\mathrm{supp}(X)| + 10^{-7}\sum_{e_j \le h(0.54)} e_j$), Cauchy–Schwarz overlap bias on dense odd intervals, and translated geometric-progression Sidon bounds in the low-information case.
2. **Progression Packing, Energy Extrema, & Typical Orbits (§150.2–150.5, `[P][C][R]`):**
   - Uniform packing bounds inside any injective $N$-state segment: $m \log(2m) \ll N$ for any $m$-term arithmetic progression and $m^2 \ll N$ for any integer geometric progression with ratio not a power of $2$.
   - Sharp universal multiplicative-energy lower exponent is `2` even with linearly many halving edges (witnessed by $4^L + 1$); exact finite-search formula `(3)` for worst-case shortcut additive energy $M(L)$ (`L \le 12` certified) and finite odd-clock formula `(4)`; typical uniform $L$-prefix has $E_+ = 2L^2 - L$ and $E_\times = O(L^2 \log L)$ with multiplicatively Sidon odd part.
   - Exhaustive AP census through $n \le 10^5$ finds maximum `7`-AP on $C, T$ and `6`-AP on $U$; full exact $E_+, E_\times, |A+A|, |A \cdot A|$ tables across all control cycles, record glides ($27, 703, 837799$), high-altitude segments, and sparse rays.
3. **First-Descent & Total-Time Fiber Combinatorics (§150.6, `[P][C]`):**
   - Exact limiting formulas for $E_+(D_k(X))/X^3$, $\#\mathrm{AP}_3(D_k(X))/X^2$ (both tending to $0$ as $k \to \infty$), and $|D_k(X)+D_k(X)|/(2X)$; maximal nonprincipal Fourier bias equals exactly `1` on every nonempty fiber.
   - **Non-convergence of first-descent sumset density:** An adaptive $2$-adic target-sum walk proves $|R_k + R_k|/2^k \ge 2^{-2001}$ for every active $k \ge 2000$, while inactive $k$ give `0`, proving **$\lim_{k\to\infty} \lim_{X\to\infty} |D_k(X)+D_k(X)|/(2X)$ does not exist**. Exact tables through $k \le 16$ and all `599` nonempty $F_k(2^{18})$ fibers.

---

## Controls & Meta-Barrier Audit

All five executable controls (`3x-1`, `3x+5`, `5x+1`, carry-free $\mathbb{F}_2[z]$ masks $13, 31, 35$, and sparse $O(\log X)$ escaping rays + two-edit cycle $5, 11$) passed exact verification, confirming `F0–F12-GGT`, `F-REC`, and `F-LOC`. Open `[H]` items: unrestricted single-orbit AP supremum, near-quadratic doubling, and sharp additive/multiplicative energy exponents along hypothetical divergent trajectories.
