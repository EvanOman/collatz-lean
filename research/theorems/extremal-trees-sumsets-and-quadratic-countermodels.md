# Stage-2 Certified Permanent-Theory Dossier #19 — Extremal Inverse Trees, Exact Finite Sumset Spectrum, and Quadratic Norm-(2,3) Countermodels

> **Epistemic status:** **STAGE-2 CERTIFIED WITH ERRATA ABSORBED.** An independent hostile cross-model referee audited every statement line by line. It recomputed every numerical claim with independently written code, replayed the original certificate bundle, and found 0 fatal errors. Errata E1–E12 are absorbed (5 repairable, 7 minor), and one finite-depth observation is recorded in §13. These are paper proofs. No Lean. The frozen conjecture `Collatz.Conjecture` remains **open**.
>
> **Markers:** [P] paper proof given here; [C] exact integer, rational or radical computation (floating point only where an explicit outward margin is stated); [R] cited input; [H] open.
>
> **Dependency map ([R]):**
> - **(W)** L. Weaver, *Stationary inverse laws, optimal window limits, and slow terminating Collatz families* (rStation, collatz paper 127 v1), §§2–9 (conditional-information and convolution method) and §12 (optimal Haar slope). **Precedent only.** Lemma 19.1 below is proved in full here.
> - **(D15)** Dossier #15 ([`late-landings-and-3adic-renyi-spectrum.md`](late-landings-and-3adic-renyi-spectrum.md)), Theorem 15.6 (exact 3-adic Rényi spectrum). This is the `q = 3` case of (8). §4 repeats its steps for `q = 5`.
> - **(D17)** Dossier #17 ([`mahler-popcount-and-level-additive-energy.md`](mahler-popcount-and-level-additive-energy.md)): Proposition 17.9 (finite Bellman bounds), Theorem 17.10 (sumset brackets `0.7358 ≤ · ≤ 0.758`), §17.12 (the conditional max–min formula (15)) and Theorem 17.14 (all-depth root invisibility). This dossier **discharges the hypothesis of §17.12**.
> - **(D12)** Dossier #12 ([`multiplicative-threshold-and-local-limits.md`](multiplicative-threshold-and-local-limits.md)), Theorem 92.3: Haar-a.e. growth `Z_t^{1/t} → 4/3`. Precedent only. Theorem 19.A strengthens it to every root, without that theorem's external input.
> - **(Mat)** E. M. Matveev, Izv. Math. 64 (2000) 1217–1269. This is the real-field form as stated in Y. Bugeaud, M. Mignotte, S. Siksek, Ann. of Math. 163 (2006), Theorem 9.4, and in A. C. García Lomelí, S. Hernández Hernández, *Powers of two as sums of two Padovan numbers*, Integers 18 (2018) #A84, Theorem 4. Used only in Theorem 19.F.
> - **(Mink)** Minkowski's bound `√|d_K|/2` for real quadratic fields (standard; e.g. Marcus, *Number Fields*, Ch. 5). Used only for the class-number-one claims in §8.1.
> - **(M)** Meta-barrier catalogue: Theorem M and `F0–F6` in [`../autopsies/wave60-meta-barrier-and-continents24-25.md`](../autopsies/wave60-meta-barrier-and-continents24-25.md); `F7` in [`../autopsies/wave65b-continents31-32-and-f7-barrier.md`](../autopsies/wave65b-continents31-32-and-f7-barrier.md); `F8` in [`../autopsies/wave70-theta1-kill-and-5n1-duality.md`](../autopsies/wave70-theta1-kill-and-5n1-duality.md); `F9` in [`../autopsies/wave82-thmh-cert-and-c46-w8-kill.md`](../autopsies/wave82-thmh-cert-and-c46-w8-kill.md); `F10` in [`../autopsies/wave99a-theorem-m-inversion-and-f10.md`](../autopsies/wave99a-theorem-m-inversion-and-f10.md).
> - Everything else is elementary and proved inline.
>
> **Scope boundary:** these are counting, entropy and countermodel theorems. The exact level counts do **not** test whether `⋃_k T^{−k}(1)` contains every positive integer, and they do not exclude a disjoint component. No cycle or divergence exclusion for the ordinary map follows. Meta-barrier **F11-NF** (§11) records why the quadratic algebra cannot supply one.

---

## 0. Setting and main results

* **Shortcut.** `T(x) = x/2` on even `x` and `T(x) = (qx+d)/2` on odd `x`, with `q ∈ {3,5}` and `d` a `q`-adic unit (odd for integer dynamics).
* **Inverse unit tree.** The root `x` ranges over `ℤ_q^×`. The inverse branches are `E(x) = 2x` and `O(x) = (2x−d)/q`, the latter only when it is a `q`-adic unit. `W_n(x;z) = Σ z^s` over length-`n` inverse paths with `s` odd choices and every vertex a unit. `W_0 = 1`, and paths count words (loops included). Dividing the root by `d` intertwines both branches with the `d = 1` tree, so `d = 1` from now on.
* **Constants (binary logs).** `H₂(p) = −p log₂p − (1−p)log₂(1−p)` and `h(p) = H₂(p) − p log₂q`. `p_c` is the unique zero of `h` in `(0,1)`. `z₊ = q/(q−1)` and `z₋ = q p_c/(1−p_c)`. Finally `p₀ = 1/(q+1)`, `H = log₂(1+1/q) = h(p₀) = max h`, `γ(p) = 1 − p log₂q` and `Δ = h/γ`.

**Theorem 19.A (extremal tree spectrum) [P].** For `q ∈ {3,5}` and every `z > 0` both limits exist, and

```
L*(z) = lim_n min_x W_n(x;z)^{1/n} = { 1 + z/q   (z ≤ z₋),   z^{p_c}   (z ≥ z₋) },
U*(z) = lim_n max_x W_n(x;z)^{1/n} = max(1 + z/q, z).                              (1)
```

Uniform equality `L* = U*` holds **exactly** on `0 < z ≤ z₊`, because `z₊ < z₋`. Hence `|T^{−k}(1)|^{1/k} → 4/3` for `(q,d) = (3,1)`, and `→ 6/5` for `(5,1)`.

**Theorem 19.B (finite sumset spectrum) [P,C].** For every fixed `r ≥ 1` and every fixed sign pattern, `lim_k k^{−1} log₂|rA_k| = λ₁+⋯+λ_r < 1`, where `A_k = T^{−k}(1)` and the `λ_j` are given by the scalar recursion (12). The deficit `D_j = 1 − Σ_{i≤j} λ_i` satisfies `D_j^{1/j} → ρ ∈ (0,1)`, with `ρ` given by (15). At `q = 3, r = 2`, the limit is `0.75491756107588770…`, in `(0.7549175610758, 0.7549175610759)`. This equals the D17 max–min formula (15).

**Theorems 19.C–19.G (quadratic norm-(2,3) models) [P,C,R].**
- **19.C.** `ℤ[√−2]` is the only imaginary quadratic order with elements of norms 2 and 3.
- **19.D.** Its shortcut with `m = 1+√−2` has nonzero primitive cycles of periods 1, 5 and 13.
- **19.E.** There is an exact local dictionary.
- **19.F.** Cycles with a fixed number of circuits are effectively finite.
- **19.G.** In `ℤ[√3]`, `ℤ[√6]` and `ℤ[√7]` an embedding threshold forces exponential escape. For `D = 3, 7` every orbit reaches 0 or 1 or escapes.

Together these give meta-barrier **F11-NF** (§11).

---

## 1. Conventions and the elementary extremal inequalities [P]

**Gaps.** A backward gap `g ≥ 1` is `g−1` doublings followed by one odd child. It is available from a unit `x` iff `2^g x ≡ 1 (mod q)`. The child is a unit iff in addition `2^g x ≢ 1 (mod q²)`. Since 2 is a primitive root mod `q²` for `q = 3, 5` (`v_q(2^{q−1}−1) = 1`), solving `2^g x ≡ 1+q (mod q²)` gives a gap `g ≤ q(q−1)` with unit child from every unit. By the binomial lift, 2 is a primitive root mod every `q^j`. [C: all units mod `q²`.]

**Mean.** Fix a binary word with `s` odd letters. Composing the forward maps `y ↦ y/2` and `y ↦ (qy+1)/2` sends terminal units onto the set of admissible roots. This set has normalized unit-Haar mass `q^{−s}`, and every intermediate vertex is automatically a unit. Hence `∫W_n(·;z) = (1+z/q)^n`. [C: coefficientwise, over all units mod `3⁹` (`n = 8`) and mod `5⁷` (`n = 6`).]

**Existence of the limits.** Splitting paths gives `min W_{n+m} ≥ min W_n · min W_m` and `max W_{n+m} ≤ max W_n · max W_m`. So both limits exist by Fekete.

**Lower bound for `U*`.** The point `x* = −1/(q−2)` satisfies `O(x*) = x*`, so `U*(z) ≥ max(1+z/q, z)`.

**Haar-a.e. upper bound.** The expected number of paths with `s/n > p_c + ε` is at most `(n+1)2^{n·max_{p≥p_c+ε} h(p)}`, which is summable. Next, apply Markov with factor `2^{εn}` to each count `N_s` with `E N_s = C(n,s)q^{−s}`, then Borel–Cantelli. Together these give, for Haar-a.e. `x` and **all** `z > 0` simultaneously,

```
limsup n^{−1} log₂ W_n(x;z) ≤ max_{0≤p≤p_c} { h(p) + p log₂ z }.                 (2)
```

The right side equals `log₂(1+z/q)` for `z ≤ z₋` (the unconstrained maximizer is `p = z/(q+z)`) and `p_c log₂ z` for `z ≥ z₋`. Therefore `L*` is at most the formula in (1).

---

## 2. The stationary information lemma [P]

Natural logs throughout §§2–4. The standard facts used are: the finite-alphabet chain rule, strict concavity of entropy, martingale convergence of conditional laws, and the stationary (not necessarily ergodic) ergodic theorem.

### 2.1 Letters and decoding

Fix a block length `M ≥ 2` and put `Q = q^M`. A **letter** is a gap word `(g₁,…,g_M)` together with a terminal unit digit `b' ∈ {1,…,q−1}`. Put `S_i = g₁+⋯+g_i`, `T = S_M`, `b = 2^{−g₁} mod q`, and

```
B = Σ_{i=1}^{M} q^{i−1} 2^{T−S_i},     D = (2^{−T}(B + Q b') − b)/q ∈ ℤ_q.        (3)
```

**Lemma 2.1.** The root `b + qx` is carried by the letter to `b' + qx'` iff `x = D + Q 2^{−T} x'`. All intermediate vertices are then units. Concatenation replaces `(D₁, D₂)` by `D₁ + Q 2^{−T₁} D₂`, and the same formula holds for a concatenation of `n` letters with `Q^n`.

*Proof.* Undo the gaps by the forward maps. The next gap begins at a unit, which forces the intermediate odd children to be units. ∎

**Decoding.**
- *Gap word from `B`.* Fix the number `l` of odd steps and the total. Then `B = q^{l−1} + 2^{g_l} B_prev` with `B_prev` odd, so `g_l = v₂(B − q^{l−1})`, and the whole gap word is recovered from `B` by recursion.
- *Concatenation.* At fixed endpoints and fixed total `S`, the concatenated `D` determines `B`. Moreover `0 < B ≤ 2^S Σ_{i≤l} q^{i−1}`.
- *Precision needed.* For `n` letters from one finite alphabet, `S = O(n)`. So two distinct words at the same `(S, b₀, b_n)` differ in `D` by a nonzero `q`-adic number whose numerator, after clearing a denominator prime to `q`, has absolute value `≤ e^{Cn}`. Hence `D mod Q^{n+m}` decodes the word once `m ≥ C'n`.

### 2.2 Processes

The **hidden state** is `(b_i, A_i)` with `A_i ∈ ℤ_q`. The **visible state** `σ_i` is a probability law on hidden states, and in the stationary process the hidden state, conditioned on the visible past, has law `σ_i`. The letter `W_i` and a finite visible label `L_i` are sampled using only `σ_i`, `b_i` and `A_i mod Q`. The next visible state `σ_{i+1}` is the Bayes update of `σ_i` given `L_i`. Two rules are used:

* **Production.** The label contains `Y_i = (A_i + D_i) mod Q` and `T_i`, and `A_{i+1} = 2^{T_i}(A_i + D_i − Y_i)/Q`.
* **Consumption.** The label is empty, `D_i ≡ A_i (mod Q)`, and `A_{i+1} = 2^{T_i}(A_i − D_i)/Q`.

In both rules the realized letter and label reveal the low digit of `A_i`. Hence `n` letters and labels determine `(b₀, A₀ mod Q^n)`. **Key consequence:** the words and labels depend on `A₀` only through `A₀ mod Q^n`, plus independent sampling randomness. So given `(σ₀, b₀, A₀ mod Q^n)`, the tail of `A₀` beyond `n` base-`Q` digits is conditionally independent of `(W, L)_{[0,n)}`. Stationary visible laws extend to two-sided processes by Kolmogorov consistency.

**Lemma 19.1.** Suppose there is `η > 0` such that, for every event `𝒟` of positive probability measurable in `(σ₀, b₀, A₀ mod Q^n)`,

```
H( W_{[0,n)} | σ₀, b₀, A₀ mod Q^n, L_{[0,n)}, 𝒟 ) ≥ η n.                            (4)
```

Then, almost surely under the stationary law, `σ₀` conditioned on any positive-mass `b` makes `A` additive-Haar on `ℤ_q`.

### 2.3 Information along a past

Let `H_j = H(b₀, A₀ mod Q^j | σ₀)`. Let `λ_i^{(r)}` be the conditional law of `A_i` given `σ_{i−r}` and the last `r` letters and labels, and let `λ_i` be the full-past limit (martingale convergence).

- **Finite-past identity.** The finite-past law is the affine unit image of the tail of `σ_{i−r}`, conditioned on its first `r` digits. So `H_{r+j} − H_r = E H(λ₀^{(r)} mod Q^j)`. These increments decrease to `f = E H(λ₀ mod Q)`, and therefore `H_j = jf + o(j)`.
- **Chain identity.** Under the full past, the next letter and label restrict `λ_i` to the realized first digit and push it forward by an affine unit map. Hence

```
−log λ₀([A₀]_j) = Σ_{i<j} −log λ_i([A_i]_1).                                          (5)
```

- **Ergodic limit.** By the stationary ergodic theorem, `j^{−1}`(5) → `F` in `L¹`, where `F ∈ [0, log Q]` is invariant with `E F = f`. Running the ergodic theorem backward shows that `F` is measurable in the full past at time 0.
- **Comparison with `σ₀`.** The log-ratio `log(λ₀-cell / σ₀-cell)` has mean `H_n − nf = o(n)`. Its negative part has mean `≤ 1`, because `E[σ₀-cell/λ₀-cell] ≤ 1` and `log⁺u ≤ u`. Hence `−n^{−1} log σ₀(b₀, [A₀]_n) → F` in `L¹`.

### 2.4 No deficit

Suppose `Pr(F < log Q) > 0`.

1. **The event.** Pick a continuity point `a < log Q` with `Pr(F < a) > 0`, and let `𝒟_n = {−n^{−1} log σ₀(b₀,[A₀]_n) < a}`. Its indicator tends to `1_{F<a}` in `L¹`.
2. **The decomposition.** Let `E = (σ₀, b₀, A₀ mod Q^n, L_{[0,n)}, b_n, S)` with `S = ΣT_i`; the last two entries cost `O(log n)`. Take `m = Cn` with `C` fixed and large. Write `A_n mod Q^m = U + V`, where `V = 2^S·(tail of A₀) mod Q^m`. Put `R = A₀ mod Q^n`, let `D_*` be the concatenated offset and `Y_*` the weighted sum of the produced digits (§3.1). Then the translation is `U = 2^S(R + D_* − Y_*)/Q^n` (production) or `U = 2^S(R − D_*)/Q^n` (consumption), reduced mod `Q^m`. By §2.2, `U` and `V` are independent given `E`, and `(U, E)` decodes the word (§2.1). Therefore

```
H(U | E, 𝒟_n) ≥ η n − O(log n),    0 ≤ H(A_n mod Q^m | E) − H(V | E) ≤ H_m − H_{n+m} + H_n = o(n).   (6)
```

   For the upper bound in (6): `E` determines `σ_n`, so `H(A_n mod Q^m | E) ≤ H_m`, and `H(V|E) = H_{n+m} − H_n`. The difference is nonnegative on every fiber.
3. **Windows.** On `𝒟_n`, a positive fraction of the `m` digits of `U` have conditional entropy `≥ ε` given `E` and their lower digits. For a fixed large `J`, choose an offset placing `≫ m/J` such positions at the starts of disjoint `J`-digit windows. On a window at position `l`, condition on `E` and on **both** lower prefixes `U_<, V_<`. The carry is then known, and `U_w, V_w` are independent. By the finite-past identity, the `V`-window entropy equals `H(λ_{n+l}^{(n+l)} mod Q^J)`, which by (5) and stationarity is within `o(J)` of `JF` in `L¹`. So on `𝒟_n`, outside an arbitrarily small fraction of environments, it is `≤ J(log Q − δ)`.
4. **Strict gain.** For independent `U', V'` on `ℤ/Q^J`: if the first base-`Q` digit of `U'` is nonconstant, a difference of two support points has `q`-valuation `≤ M−1`. It therefore generates a subgroup of order `≥ Q^{J−1}`. Equality `H(U'+V') = H(V')` would force `V'` to be invariant under that subgroup, hence `H(V') ≥ (J−1)log Q`. Choose `Jδ > log Q`. Compactness then gives a gain `≥ c_J > 0`. The chain rule `H(Z|E) ≥ Σ_w H(Z_w | E, U_<, V_<)` and `H(V|E) = Σ_w H(V_w | E, U_<, V_<)` (independence) add these gains to `≫_J n·Pr(𝒟_n)`, contradicting (6).

So `F = log Q` a.s. All increments of `H_j` are then maximal, which is the conclusion. ∎

---

## 3. Uniform block densities [P]

**Theorem 19.2.** Take a finite Markov letter alphabet as in (3), with reference probabilities `r_b(·)` at each `b`, satisfying:
- each letter has a **type** of fixed total, and the types are chosen with probabilities independent of `b`;
- every type has conditional letter entropy `> log Q` at every `b`;
- one type of positive probability realizes every `D mod Q` at every `b`, with at least two positive-probability letters per digit.

Then `f_{b,k}(x) = Q^k Pr_b(D_concat ≡ x mod Q^k)` satisfies `min_{b,x} f_{b,k}(x) = exp(−o(k))`.

### 3.1 Production: reverse relative entropy

Start from `(b, A₀ = 0)` with the point mass as visible law.

**Correction step.** Given `σ`, let `v` be the predicted law of `Y = (A+D) mod Q` under the reference choice, `u` the uniform law, and `d₀ = ‖Qv − 1‖_∞`. With probability `β = d₀/(d₀+ε)`, independently of the hidden state given `σ`, make a correction:
- draw `Y` from `u + (1−β)(u−v)/β`;
- then use the covering type with digit `Y − A mod Q`, choosing fairly between two preselected letters.

The correction law is within `ε/Q` of uniform coordinatewise, so it is a probability vector. The mixture makes `Y` exactly uniform given the visible past. Choose `ε` so that `(correction-law entropy) + log 2 > log Q`. The label is `(flag, type, Y, T)`.

**Stationary limits.** The law-valued chain is Feller: digit tests are clopen, branch maps are continuous, and a label of vanishing mass contributes at most its mass. So Cesàro limits are stationary. Each stationary limit satisfies (4), by the following computation. The flag is not a function of the word, so compute `H(W | L, init) = H(W, L | init) − H(L | init)`. Per step, the flag/type entropy appears in both terms. The word costs `≥ log Q + η` (normal type or correction), while the label digit `Y` costs `≤ log Q`.

By Lemma 19.1 every stationary limit is Haar given `b`. There `d₀ = 0` and hence `β = 0`. So the averaged correction probability tends to 0, uniformly in the start.

**Cost.** Given the controlled past, the letter law is a mixture with reference weight `1−β`. Its divergence from the reference law is at most `β log(1/r_min)`. Hence `D(P_k ‖ R_k) = o(k)` on the first `k` words.

**Output.** With zero start, `D_concat ≡ Y₀ + Q2^{−T₀}Y₁ + ⋯ + Q^{k−1}2^{−(T₀+⋯+T_{k−2})}Y_{k−1} (mod Q^k)`. It is uniform under `P`, since each digit is a known unit permutation of a uniform digit. Data processing gives

```
d_k := max_b Q^{−k} Σ_x −log f_{b,k}(x) = o(k).                                       (7)
```

### 3.2 Consumption: uniformity

Group `k` letters into a superletter. From state `(b, x)`, draw the reference superletter conditioned on `D ≡ x (mod Q^k)` and move to `(b', 2^T(x−D)/Q^k)`.
- **Positivity.** Every target cell has at least two representations (covering recursively, with the choice at the last digit). So the policy entropy is bounded below and (4) holds in base `Q^k`.
- **Invariant laws.** By Lemma 19.1, every invariant law is Haar given `b`.
- **Average cost.** The one-step cost is `c_k(b,x) = k log Q − log f_{b,k}(x)`. It is locally constant, and its invariant expectations are `≤ k log Q + d_k`. Since the chain is Feller on a compact space, the limsup of average costs is at most this bound, uniformly in the start.
- **Conclusion.** After `j` superletters the controlled law is supported on the prescribed cell mod `Q^{jk}`. So `jk log Q − log f_{b,jk}(x) ≤ D(P‖R) = Σ(expected costs) ≤ j(k log Q + d_k) + o(j)`. Extending to lengths `jk + r` (`0 ≤ r < k`) that are not multiples of `k` costs at most the covering-type constant `r log(2Q/ξ_min)` (fixed for fixed `k`). Then let `k → ∞` using (7). ∎

### 3.3 Homogeneous blocks from every root, and the lower half of (1)

Fix `0 < p < p_c`, `M` large and `T_N = ⌈M/p⌉`.

- **Normal type.** At digit `b`: uniform over compositions of `T_N` into `M` positive parts with `2^{−g₁} ≡ b (mod q)`, and independent uniform `b'`. Fixing one `g₁ ≤ q−1` leaves `≥ C(T_N−g₁−1, M−2)` choices. That is `M H₂(p)/p − o(M) > M log₂q` bits.
- **Covering type.** Set `b' = 1`, `g₂ = ⋯ = g_{M−1} = 1` and a common total `T_F > 2φ(q^{M+1}) + M + T_N`. For digit `j`, solve
  `2^{−g₁} Σ_{i=0}^{M−2}(q/2)^i ≡ b + qj − q^{M−1}2^{−T_F} − q^M 2^{−T_F} b' (mod q^{M+1})`.
  Both sides are units, and 2 is a primitive root mod `q^{M+1}`, so there are two solutions `g₁` within two periods. The last gap absorbs the remaining total. A uniform digit plus a fair choice gives entropy `log(2Q)`.
- **Counting.** Give the covering type probability `ξ` with `2^n ξ^{δn} ≤ Q^{−2n}`. By Theorem 19.2, every root cell carries mass `≥ Q^{−n}e^{−o(n)}` on words with `≤ δn` covering blocks. Each such word has probability `≤ N^{−(1−δ)n}`, where `N` is the minimum normal count. Take the most numerous total and pad with doublings to the common length `ℓ = nT_N + ⌈δn⌉T_F`. This gives `≥ 2^{n((1−δ)log₂N − M log₂q) − o(n)}` distinct unit paths with exactly `Mn` odd steps, from **every** unit root. Choose the parameters in the order `M`, then `δT_F`, then `ξ`, then `n`.

The resulting rate is `h(p) − o(1)` at odd frequency `→ p`. Supermultiplicativity and the supremum over `p` (endpoints by limits) prove `L* ≥` the formula in (1).

**Haar slope.** Concatenating blocks with tolerances tending to 0 gives, from every unit, infinite rays with liminf odd frequency arbitrarily close to `p_c`. By (2) the supremum is exactly `p_c` Haar-a.e. This resolves the optimal-slope question of (W) §12 in the unit tree. The fixed point `x*` shows that "a.e." cannot be dropped.

> **External-Review & Non-Looping Note (Wave 117 Re-Audit):** When deriving an explicit stopping-time lower bound `\max_{n \le N} \sigma_T(n) \ge (1/(1 - p_c \log_2 3) - o(1))\log_2 N = (41.6776\ldots - o(1))\ln N` from §3.3 (as in Dossier #21 §10 and Wave 116B C129), apply §3.3 at a non-periodic integer unit root such as `y = 5` (`\sigma_T(5) = 5`) so that no path loops through `1 \to 2 \to 1` (since `y = 1` counts words with loops included). Because this consequence matches the Lagarias–Weiss stochastic-model constant and supersedes the published `6.14316 \ln n` bound of Applegate–Lagarias (2003) via the asymptotic entropy-rigidity engine `Lemma 19.1` (untestable by finite computation; passed line-by-line hostile re-audit in Wave 117 with zero broken inferences), external expert review of `Lemma 19.1` is recommended before citing the stopping-time corollary as established literature.

---

## 4. Upper half of (1) [P; q = 3 is D15 Thm 15.6]

Let `G_i` be i.i.d. geometric gaps, `Pr(g) = p(1−p)^{g−1}`. Put `X = Σ_{i≥1} q^{i−1}2^{−S_i}`, let `μ_n` be the law of `X mod q^n`, and for `a > 1` put `P_n = −log Σ μ_n^a` and `b_a = −log Σ_g (p(1−p)^{g−1})^a`. Then

```
lim P_n/n = min((a−1) log q, b_a).                                                    (8)
```

For `q = 3` this is D15 Theorem 15.6. For `q = 5` the proof is verbatim:
- **Upper bounds.** Superadditivity follows from the mixture-of-affine-copies structure and convexity. Counting and the diagonal give the upper bound.
- **Lower bound.** Use the variational inequality `aD(Q‖M) + (a−1)H_Q(Z) ≥ −log ΣM_Z^a`, and split at `n` with `m = Cn` as in (9) of D15. Then decode the prefix: the likelihood ratio is `≤ e^{κn}` with `κ = (a−1)log q + 1`, which gives exponential moments of the total. Finish with windows on `ℤ/q^J`. The only change for `q = 5` is the equality case: a nonconstant first base-5 digit of `U` gives a difference that is a unit of `ℤ/5^J`, so it generates the whole group, as for `q = 3`.

**Consequence.** Letting `a → ∞` gives `max_x q^n μ_n(x) = exp(n·max(0, log(qp)) + o(n))`.

**Tree count.** Take `p = z/(q+z)` and `c = 1+z/q`, so that `p ≤ 1/q ⇔ z ≤ z₊`. A gap string whose `s`-th odd step falls at time `l` forces `X ≡ x (mod q^s)`, and it has probability `p^s(1−p)^{l−s} = q^{−s}z^s c^{−l}`. Distinct strings are disjoint events, so their total `z`-weight is `≤ c^l max_y q^sμ_s(y)`. Summing over `s, l ≤ n` (plus the all-even word) gives `W_n ≤ c^n e^{o(n)}` uniformly for `z ≤ z₊`. For `z > z₊`, compare termwise: `W_n(z) ≤ (z/z₊)^n W_n(z₊) ≤ z^n e^{o(n)}`. With §1 this proves `U*` in (1). ∎

---

## 5. Roots, renewals, finite radii [P,C]

**Integer levels.**
- *Non-unit vertices.* After a non-unit vertex only doublings remain. So the unrestricted weight is `≤ W_n + zΣ_{j<n}W_j`, which has the same exponential rate.
- *Positivity.* From root 1 every integral inverse child is a positive integer. Each leaf determines its word by forward iteration, so `|A_k|` is the unrestricted weight at `z = 1`, and `|A_k|^{1/k} → 1+1/q`.
- *Root 1 for `z > z₊`.* A positive path from 1 ends at `≤ 2^n/q^s`, so `s/n ≤ log_q 2`. For `z > z₊` this gives `limsup W_n(1;z)^{1/n} ≤ z₊(z/z₊)^{log_q 2} < z`.

**Loops.** A return word at `x*` is the forward parity itinerary of `x*` in `ℤ_(2)`. That itinerary is all-odd, so the all-odd loop is the only return. Excursions that leave the loop add no exponential factor.

**Computable simultaneous minimizer.** At depth `n` discard the clopen set where some `j`-odd count exceeds `(n+1)⁴C(n,j)q^{−j}`. Its mass is `≤ (n+1)^{−3}`, and the total over `n ≥ 2` is `≤ ζ(3) − 9/8 < 1`. Choose digits one at a time, keeping a cell whose good mass, computed exactly through depth `N`, exceeds the tail `Σ_{n>N}(n+1)^{−3}`. The resulting root satisfies (2) at every `z`, so it realizes `L*`.

**Renewal identities.** With `G_x(t) = Σ W_n(x;z)tⁿ = 1 + tG_{2x} + zt·1_{legal}G_{(2x−1)/q}`:

```
q=3:  G_{−1} = (1 + tG_{−2})/(1 − zt),        G_1 = (1 + t + t²G_4)/(1 − zt²)
q=5:  G_{−1} = (1 + t + t²G_{−4})/(1 − zt²),  G_1 = (1+t+t²+t³+zt⁴+t⁴G_{16}+zt⁵G_6)/(1 − z²t⁵)      (10)
```

[C: all four verified as polynomial identities in `z` through `t^15`.] The roots of the D17 models, normalized by `d`, are `1, −1, −5, −17, 187/5` for `q = 3` and `1` for `q = 5`. All are covered by Theorem 19.A. **(E1)**

**Phase boundaries [C]** (error `< 10^{−12}`):

| q | p_c | z₊ | z₋ |
|---|---:|---:|---:|
| 3 | 0.609089767924 | 3/2 | 4.674396201058 |
| 5 | 0.423345949563 | 5/4 | 3.670709927752 |

**Exact unit counts `W_n(x;1)` [C]:**

| q, x | n=8 | 16 | 24 | 32 |
|---|---:|---:|---:|---:|
| 3, −1 | 16 | 154 | 1542 | 15412 |
| 3, 1 | 10 | 105 | 1020 | 10179 |
| 5, −1 | 7 | 35 | 150 | 622 |
| 5, 1 | 4 | 19 | 78 | 330 |

**Exact finite radii.** Work on the units mod `q^h` (`h ≥ 2`). Let `P` be the doubling permutation. For each eligible row (`2i ≡ 1 mod q` with unit child), `J_τ` puts a 1 at one of the `q` lifts of `(2i−1)/q mod q^{h−1}`; all other rows are zero. Then

```
L_z(h) = min_τ ρ(P + zJ_τ),   U_z(h) = max_τ ρ(P + zJ_τ).                             (11)
```

These are attained by Bellman (row-wise min/max) operators; irreducibility follows from doubling. They have the following properties:
- **Sandwich.** Min-Bellman `≤` true counts `≤` max-Bellman pointwise, so `L_z(h) ≤ L*` and `U* ≤ U_z(h)`.
- **Monotonicity.** Lifting a sub- or supersolution from `h` to `h+1` shows `L_z(h)` nondecreasing and `U_z(h)` nonincreasing in `h`.
- **Convergence.** For `h ≥ n+1` the Bellman iterates on 1 equal the true counts. Comparing with the eigenvector gives `min_x W_n^{1/n} ≤ L_z(h)` and `U_z(h) ≤ max_x W_n^{1/n}`, so `L_z(h) → L*` and `U_z(h) → U*`.

**Rational enclosures at `z = 1` [C]** (Collatz–Wielandt, outward rounding):

| q | h | L₁(h) | U₁(h) |
|---:|---:|---|---|
| 3 | 10 | [1.3324254479688, 1.3324254479689] | [1.3345121365775, 1.3345121365776] |
| 3 | 11 | [1.3327318739282, 1.3327318739283] | [1.3340759196440, 1.3340759196441] |
| 3 | 12 | [1.3329408136427, 1.3329408136428] | [1.3338051333576, 1.3338051333578] |
| 5 | 10 | [1.198100, 1.198200] | [1.203380, 1.203470] |
| 5 | 11 | [1.198700, 1.198770] | [1.202220, 1.202310] |
| 5 | 12 | [1.199000, 1.199300] | [1.200800, 1.202100] |

The `q = 3` rows are the referee's tighter integer certificates. Each lies inside the original intervals. The `q = 5` rows are the original intervals, which independent full-state (`h = 10`) and eligible-parent (`h = 11, 12`) certificates confirm (see the reproduction section). No limit inference uses the apparent convergence.

---

## 6. Theorem 19.B — exact finite sumset spectrum [P]

Binary logs. `A_k = T^{−k}(1)` with `d = 1`. Put `G(s,λ) = max_{0≤p≤p₀} (s h(p) − λ)/γ(p)`. Define `λ₁ ≥ λ₂ ≥ ⋯` by

```
min_{0≤s≤1} Φ_j(s) = 0,    Φ_j(s) = 1 − s + Σ_{i≤j} G(s, λ_i),                        (12)
```

and let `s_j` be the smallest minimizer. Then

```
lim_k k^{−1} log₂ |rA_k| = λ₁ + ⋯ + λ_r < 1     (r ≥ 1; any fixed signs).              (13)
```

### 6.1 The recursion

**Properties of `G`.**
- For `s > 0` the maximizer is unique: the derivative sign `s(h'γ + h log₂q) − λ log₂q` is strictly decreasing.
- `∂_s G = Δ(p*)`.
- `G(s, 0) ≥ sH/γ(p₀)`, `G(s, sH) = 0` and `G ≥ −λ`.
- `Φ_j` is convex in `s`.

**Properties of `λ_j` and `s_j`.**
- `λ₁ = H` with `s₁ = 1`, because `Δ(p₀) < 1`.
- Inductively, `min Φ_j` is strictly decreasing and continuous in `λ_j`. It is `> 0` at `λ_j = 0`, and at `λ_j = 1 − Σ_{i<j}λ_i` it is negative near `s = 0`. This gives a unique `λ_j` and `s_j > 0`.
- `λ_j ≤ λ_{j−1}`, `s_j` is nonincreasing, and `λ_i ≥ s_j H` for `i ≤ j`.

### 6.2 Upper bound (nested cuts)

**Bands.** For each of the `r` inverse paths, use the suffix multipliers `W'_l = 2^{k−l}q^{−s(l)}`. Sort the paths by maximal multiplier `V₁ ≥ ⋯ ≥ V_r ≥ V_{r+1} = 1`. Band `j` has log-width `R_j = k^{−1}log₂(V_j/V_{j+1})`. Path `i` enters at the last occurrence of its maximum and is cut at the last crossing of each `V_j` (`j > i`). Crossings lose at most a factor 2, and the bookkeeping costs `e^{o(k)}` for fixed `r`.

**Rates.** An active path `i` spends time `t_{ij}k` in band `j` with odd fraction `p`. By (1) at `z = qp/(1−p) ≤ 1 ≤ z₊` (for `p ≤ p₀`), its count is `≤ 2^{k t_{ij} h(p) + o(k)}`, uniformly from any entering label. For `p > p₀` use `H`. Non-units are handled by first exit. Since `G(s_j, λ_i) ≤ 0`, the rate `e_{ij}` satisfies `s_j e_{ij} ≤ λ_i t_{ij} + G(s_j, λ_i)R_j + o(1)`.

**Cuts.** Cutting at band `l` leaves an interval of length `O_r((k+1)V_{l+1})`, which gives log-count `≤ Σ_{j≤l}Σ_{i≤j} e_{ij} + Σ_{j>l} R_j + o(1)`. Average these bounds with weights `Pr(l ≥ j) = s_j`. The width coefficients vanish by (12) and `Σ_j t_{ij} ≤ 1`, which proves the upper bound.

### 6.3 Lower bound (schedule and projection)

**Schedule.** Let `p_{ij}` maximize `G(s_j, λ_i)` and put `γ_{ij} = γ(p_{ij})`. Set `R_i = γ_{ii}(1 − Σ_{j>i} R_j/γ_{ij})` and `t_{ij} = R_j/γ_{ij}`. Then `Σ_j R_j min(1, Σ_{i≤j}Δ(p_{ij})) = Σ_i λ_i` (14).

**Construction.** Realize the schedule with the homogeneous blocks of §3.3, which are root-uniform. A block of multiplier `W = 2^ℓ/q^v` with `D₀` uniform choices yields clouds of Frostman exponent `log D₀/log W → Δ(p_{ij})`. Then:
- Independent clouds with slopes on a fine mesh project to sums of entropy `≥ R(min(1, Σδ_i) − o(1))` at resolution `2^{−R}`. This follows from conditional collision bounds on `m`-bit windows, summed over dyadic annuli, plus Jensen.
- Apply this band by band, conditioning on earlier bands.
- The tree realizes the mesh slopes as `2^{jP₀}q^{−v}`, which are dense by irrationality of `log₂q`, using reserved terminal lengths.

Taking an above-average slope vector proves (14) as a lower bound. This completes (13). ∎

### 6.4 Identification with D17 (15)

At `q = 3`, D17 §17.12's `max_{u,p,t} (1−u)H + min(uγ(p), γ(t), uh(p) + h(t))` equals `λ₁ + λ₂`:
- **≥:** take `u = t₁₂`, `p = p₁₂` and `t = p₂₂`. The three entries agree by (14) and `s₂ < 1`.
- **≤:** weight the three entries by `−G(s₂,λ₁)`, `−G(s₂,λ₂)` and `s₂`. These sum to 1 by (12), and the definition of `G` bounds the result by `(1−u)H + uλ₁ + λ₂`.

[C: the three-way-equality ridge maximum equals `0.754917561075887703`. The maximizer is `(u,p,t) ≈ (0.938903, 0.140676, 0.170629)`.]

---

## 7. Large-order law [P,C]

Let `D_j = 1 − Σ_{i≤j}λ_i` and `L(u) = u + G(1,u)`. Then

```
lim_j D_j^{1/j} = ρ,    min_{t>0} [ 1/t + Σ_{k≥0} L((1−ρ)ρ^{−k−1}/t) ] = 1,   0 < ρ < 1.      (15)
```

**Properties of `L`.**
- `L` is positive, convex and nonincreasing.
- For `u ≥ H`, writing `d = −G(1,u)`, we have `u = d + log₂(1 + q^{−1−d})`. So `L(u) = log₂(1 + q^{−1−d}) ≪ q^{−u}`.
- The minimum in (15) is continuous and strictly increasing in the ratio, from 0 to ∞. This gives existence and uniqueness of `ρ`.

**Proof of the limit.** Use the identity `1 + Φ_j(s)/s = D_j/s + Σ_i L((D_{i−1} − D_i)/s)`. Compare `(D_i)` with geometric profiles at record highs and lows of `D_j/r^j`, using the monotonicity of `L'`. Combined with (12), this proves (15). In particular **no fixed order reaches full exponent**.

**Rational brackets [C]** (lower endpoints, width `10^{−13}`). The referee's independent solver agrees to at least 15 digits:

| r | q = 3 | q = 5 |
|---:|---:|---:|
| 1 | 0.4150374992788 | 0.2630344058337 |
| 2 | 0.7549175610758 | 0.5260688116675 |
| 3 | 0.8846180070084 | 0.7397431852865 |
| 4 | 0.9454604872675 | 0.8432027730200 |

At `q = 5`, `λ₂ = λ₁` because `2Δ(p₀) < 1`. So `r = 2` gives `2log₂(6/5)`, as stated in D17 §17.12.

**Deficit roots [C]** (floating point, 12 digits): `ρ(3) ≈ 0.469182103`, `ρ(5) ≈ 0.610602460`. The ratios `D_j/D_{j−1}` for `j = 7, 8, 9` are `0.46920, 0.46910, 0.46922` (q=3) and `0.60854, 0.60930, 0.61116` (q=5).

**Certificate method (original bundle).**
- *Upper certificates.* Tangent-line bounds for the concave `h`; the ratio is maximized at an endpoint. Then check that `s` is nonincreasing, `λ_i ≥ s_jH`, and the `Φ_j` bounds are nonpositive.
- *Lower certificates.* Rounded-down widths in (14).
- *Logarithms.* A 32-term `atanh` series at scale `10^{26}` with outward allowances. No floating-point optimizer is used.

---

## 8. Quadratic norm-(2,3) shortcuts [P,C,R]

Let `𝒪` be a quadratic order containing `π` and `m` with `|N(π)| = 2` and `|N(m)| = 3`, and let `d` be a unit. The map is `T(z) = z/π` if `π | z`, and `T(z) = (mz+d)/π` otherwise. Divergence means escape from every bounded set in the Minkowski embedding.

### 8.1 Theorem 19.C — classification [P]

An element of norm 2 in an imaginary order has trace `|t| < 2√2`. So its discriminant `t² − 8` places it in `ℚ(√−2)`, `ℚ(√−7)` or `ℚ(i)`.
- **`ℚ(i)`:** `a² + b² = 3` is impossible.
- **`ℚ(√−7)`:** `4N = (2a+b)² + 7b² = 12` is impossible.
- **`ℚ(√−2)`:** `√−2` and `1 ± √−2` exist. A suborder of conductor `f > 1` has no element of norm 2, since `a² + 2f²b² = 2` forces `f = 1`. **(E4)**

Hence the ring is `ℤ[√−2]`. It is norm-Euclidean (rounding leaves `|·|² ≤ 3/4`), and its units are `±1`. No class-number list is used. [C: brute force over squarefree `−2000 ≤ D < 0` finds only `D = −2`.]

**Real examples.** For `w = √D`:

| D | π | m | (Nπ, Nm) | ε |
|---:|---|---|---|---|
| 3 | 1+w | w | (−2, −3) | 2+w |
| 6 | 2+w | 3+w | (−2, 3) | 5+2w |
| 7 | 3+w | 2+w | (2, −3) | 8+3w |

All three are PIDs [R: Mink]:
- The Minkowski bound `√(4D)/2 < 3` leaves only the ramified prime above 2, which is principal.
- The negative Pell equation fails mod 3 (`D = 3, 6`) or mod 7 (`D = 7`), and a search over `b ≤ 1, 2, 3` gives the fundamental units listed. [C]

This is not a classification of real quadratic PIDs. Note that 3 is inert in `ℚ(√2)` and `ℚ(√17)`, and 2 is inert in `ℚ(√13)`.

### 8.2 Theorem 19.E — local dictionary [P,C]

**Parity code.** The residue fields have sizes 2 and 3, and `m, d ≡ 1 (mod π)`. One step multiplies the `π`-adic distance of same-parity inputs by 2. So the parity code is an onto isometry `𝒪_π → ℤ₂` that conjugates `T` to the shift and preserves Haar measure. It is a metric statement only.

**Cycle equation.** A forward word of length `S`, with ones at `A₀ < ⋯ < A_{K−1}`, gives `π^S z_S = m^K z₀ + d Σ_j m^{K−1−j}π^{A_j}`. For `S > 0`, `π^S − m^K` is a nonzero `π`-unit (the norms differ). Integrality of the rational solution is exactly divisibility in `𝒪`. Unit offsets are conjugate via `z ↦ dz`.

**Drift and accelerated law.** The linear cocycle has mean log absolute norm `½log 3 − log 2 = ½log(3/4) < 0`. In `ℤ[√−2]` an (odd, even) pair has modulus multiplier `√3/2`. For the accelerated map on odd points, Haar gives i.i.d. gaps with `Pr(g) = 2^{−g}`, and after `k` odd transitions the law mod `m^k` is that of

```
X = d Σ_{j≥1} m^{j−1} π^{−S_j} ∈ 𝒪_m^×,                                               (16)
```

with diagonal collision factor `3^{a−1}Σw_g^a`, which equals 1 at `a = 2`.

**Rényi transfer (scope).** When 3 splits, `𝒪/(m^J) ≅ ℤ/3^J` additively, and every step of §4 transfers. The decoding step needs only that distinct numerators have nonzero integer norm `< 3^{Cn}`. So (8) holds for (16) with geometric gaps in the split case. When 3 ramifies, a unit generates an additive subgroup of order only `3^{⌈J/2⌉}`, and **no claim is made**.

**Orders of `π mod m^k`, k = 1..4 [C].** Every row realizes all 1024 parity words of length 10:

| D | (π, m) | orders | 3 |
|---:|---|---|---|
| −2 | (w, 1+w) | 2, 6, 18, 54 | split |
| −2 | (w, 1−w) | 1, 3, 9, 27 | split |
| 3 | (1+w, w) | 1, 3, 3, 9 | ramified |
| 6 | (2+w, 3+w) | 2, 6, 6, 6 | ramified |
| 7 | (3+w, 2+w) | 1, 3, 9, 27 | split |
| 7 | (−3−w, 2+w) | 2, 6, 18, 54 | split |

---

## 9. Imaginary cycles

### 9.1 Theorem 19.D — exact census in `ℤ[√−2]` [C]

**Setup.** `π = w`, `m = 1 + ew`, `d = 1`, `z = a + bw`. For odd `a`, first map `(a,b) ↦ (a+1−2eb, b+ea)`; in both cases then map `(a,b) ↦ (b, −a/2)`.

**Census.** All `1001²` starts in `[−500,500]²` were followed with exact cycle detection and no box cutoff, allowing trajectories to leave the square. Every start is classified:

| e | period | basin in square | cycle (in order) |
|---:|---:|---:|---|
| +1 | 1 | 1 | (0,0) |
| +1 | 1 | 334000 | (−1,0) |
| +1 | 5 | 556723 | (−2,0),(0,1),(1,0),(1,−1),(0,−2) |
| +1 | 13 | 111277 | (−24,10),(10,12),(12,−5),(−5,−6),(−11,−4),(−15,1),(−14,8),(8,7),(7,−4),(3,−8),(−5,−10),(−15,−8),(−23,−1) |
| −1 | 1 | 1 | (0,0) |
| −1 | 3 | 1002000 | (−1,−1),(0,1),(1,0) |

**Orbit statistics.**
- `e = +1`: longest preperiod 334 at (−257,−440); longest finite first strict norm drop 202 at (−281,−92); peak norm 32784038288, from (111,468), attained at (12780,−127712).
- `e = −1`: longest preperiod 332 at (431,−288); longest finite first strict norm drop 235 at (455,−18); peak norm 12741367654, from (−481,−234), attained at (−61046,−67137).

The cycle equations hold exactly with `(S,K) = (5,2), (13,8), (3,2), (1,1)`.

**Symmetries [P].** Replacing `d` by `−d` negates orbits. Complex conjugation sends `(π, m)` to `(−π, m̄)`, so it does not identify the two columns at fixed `π`. **[H]** Whether every orbit is bounded is open.

### 9.2 Theorem 19.F — finitely many cycles per circuit count [P,R: Mat]

A circuit is a maximal positive odd run followed by a positive even run, in cyclic order. Fix `l ≥ 1`, either `e`, and either unit offset. Constant words give only fixed points, because the slopes are not of modulus 1.

**Separation.** Write `m^K = A + Bw` and `π^S = C + Dw`, with `S ≥ K ≥ 1`. Then `|π^S − m^K|² = (C−A)² + 2(D−B)² = 2^S + 3^K − 2(CA + 2DB) ≥ 1`.

**Matveev bound.** Apply (Mat), real case, with `n = 2`, `D = 1`, `A₁ = log 2 ≤ 1`, `A₂ = log 3 ≤ 2` and `B₀ = 2S+2 ≥ S`, to `Λ = (smaller of 2^S, 3^K)/(larger) − 1 ≠ 0`. This gives `|Λ| > (eB₀)^{−E}` with `E = 10^{10} > 1.4·30⁵·2^{4.5}·2`. The reverse triangle inequality and `1 − √r ≥ (1−r)/2` then give

```
|π^S − m^K| ≥ ½ max(2^{S/2}, 3^{K/2}) (4B₀)^{−E}.                                       (17)
```

**Bounding the cycle.**
- *Minimum modulus.* On a nonzero cycle, `π^S/m^K = Π_{odd}(1 + d/(mz_i))`. Let `Y = min|z_i|`. If `Y ≥ 2S`, the deviation is `≤ e^{S/Y} − 1 ≤ 2S/Y`, so `Y ≤ 4S(4B₀)^E` (trivially true if `Y < 2S`).
- *Odd runs.* The odd map has centre `d/(π−m)` with `|·| ≤ 1`. An odd run of length `a` starting at `u` forces `π^a | (π−m)u − d ≠ 0`, so `2^{a/2} ≤ 4(|u|+1)`. The next run start satisfies `|u_next| + 1 ≤ 16(|u|+1)²`.
- *All run starts.* Starting at the minimum, put `R₀ = 1 + 4S(4B₀)^E` and `R_{i+1} = 16R_i²`. Then all run starts are bounded by `R_{l+1}` and `K ≤ 2l log₂(4R_{l+1})`.
- *Steps vs odd steps.* `2^{S/2} ≤ (√3+1)^K < 2^{3K/2}` gives `S < 3K`.
- *Conclusion.* `S < 6l log₂(4R_{l+1}) = O_l(1 + log S)`, with an explicit integer stopping rule (`log₂R₀ ≤ 4 + log₂S + E(4 + log₂S)` and `x ↦ 4 + 2x`). This is finite for each `l`. ∎

No all-circuit bound follows (F5b).

---

## 10. Theorem 19.G — real embeddings [P,C]

Write `z^±` for the embeddings, `P = |π^−|`, `M = |m^−|` and `C₀ = 1/(M−P)`.

| D | P | M | C₀ | rational strip |
|---:|---|---|---|---:|
| 3 | √3−1 | √3 | 1 | 1 |
| 6 | √6−2 | 3−√6 | 5+2√6 | 10 |
| 7 | 3−√7 | √7−2 | 1/(2√7−5) | 4 |

**Escape test.** If `u = |z^−| > C₀`, the next value is `u/P` or `≥ (Mu−1)/P`. Moreover `(Mu−1)/P − C₀ = (M/P)(u − C₀)`. So

`|z_t^−| ≥ C₀ + min(1/P, M/P)^t (u − C₀)`,

which is exponential escape. The inequality `u > C₀` must be strict: `1` is fixed for `D = 3`. Every rational integer `n` with `|n| ≥ 2` escapes for `D = 3`. In all three fields escape has density one in coefficient squares, since the strip contains `O(B)` lattice points of `[−B,B]²`. The estimates persist under `π ↦ −π`.

**Dichotomy for `D = 3, 7` (π as tabulated).**
- *Positive embedding.* Here `m^+ = π^+ − 1`, so `|z^+|` contracts toward `[−1,1]`, and the excess shrinks by a factor `m^+/π^+ < 1` per step.
- *Bounded orbits.* An orbit that stays in the strip is bounded, hence eventually periodic. Any cycle satisfies `|a + b√D| ≤ 1` and `|a − b√D| ≤ strip`, which forces `|b| ≤ (1+strip)/(2√D) < 1`. So `b = 0`, and direct substitution leaves the fixed points `0, 1`.
- *Conclusion.* **Every orbit reaches 0 or 1, or escapes exponentially.** Only 0 maps to 0.

**`D = 6`.** The fixed points are `0` and `−1`. The odd positive slope `(3+√6)/(2+√6) > 1`, and the strip is noncompact. **[H]** No exclusion of further cycles or of strip-confined unbounded orbits.

**Census [C]** (exact radical comparisons, every start of `[−500,500]²` classified):

| D | certified escape | nonzero fixed point | zero |
|---:|---:|---:|---:|
| 3 | 1001957 | 43 (→1) | 1 |
| 6 | 1001989 | 11 (→−1) | 1 |
| 7 | 1001989 | 11 (→1) | 1 |

**Norm along `D = 3` orbits [P,H].**
- *Positive embedding on escape.* On escape, `z_t^+` eventually lies in `[0,2]`, and immediately after each late odd step `z_t^+ ≥ 1/π^+`. Along those times `|N(z_t)| → ∞` exponentially, so bounded norm along an escaping orbit is impossible.
- *Dips.* Each even step halves `|N|` exactly. A visit to `1 ≤ |N| ≤ B` after an odd step at time `r` needs an even run of length `l ≥ r log₂(1/P) − O_B(1)`. Hence there are `O_{B,z₀}(log(n+2))` such visits through time `n`, and the norm escapes in natural density.
- *Large-to-small examples.* The starts `π^l ε^{−l}` show that a large conjugate can precede a later return to norm 1.

**[H]** Whether a single escaping orbit makes infinitely many bounded-norm visits is open.

---

## 11. Meta-barrier F11-NF and scope [P,C,R: M]

**F11-NF (relativized statement).** Consider the class consisting of the rational shortcut and the quadratic-order shortcuts with:
- a binary norm prime and a ternary norm prime;
- a unit offset;
- unique factorization;
- the parity isometry (§8.2);
- negative mean log norm of the linear cocycle;
- the geometric-gap law (16);
- the exact cycle equation.

This class contains `ℤ[√−2]` with `m = 1+√−2`, which has **three** nonzero primitive cycles (periods 1, 5, 13) despite a finite unit group and contracting mixed multipliers. It also contains `ℤ[√7]` with `π = −3−√7`, which **escapes** (e.g. from 5; every nonzero start in `[−500,500]²` escapes [C]). Both models also have cyclic ternary quotients and primitive-root orders of `π`. Assuming the split-case transfer of §8.2, they also satisfy the exact Rényi spectrum (8). **(E10)** Hence no proof that uses **only** these shared hypotheses can establish uniqueness of the nonzero periodic orbit, or boundedness of all orbits.

**What escapes the barrier.** The ordered invariant cone of positive integers, which the imaginary order lacks, and contraction of both embedding averages, which the escaping example lacks. In particular:
- *negative average norm multiplier* is insufficient for nondivergence;
- *contracting mixed pairs plus these local laws* are insufficient for cycle uniqueness.

**Five-control gauntlet [C]:**

| Control | Check and verdict |
|---|---|
| `3x−1` | 5 and 17 have shortcut periods 3 and 11. Unit scaling transports every tree pressure, so the pressure alone cannot remove these cycles. |
| `3x+5` | 187 has period 27. Same scaling, and the positive level coincides with the 3-adic tree. |
| `5x+1` | 13 and 17 have period 7, and 1 has period 5. The critical tilts change, and the inverse argument still works. |
| Carry-free `𝔽₂[t]` | Divisor `t`, multiplier `1+t`, offsets 13, 31, 35 (binary masks) give cycles (1,7,2), (1,14,7,11), (1,16,8,4,2). The decoding needs integer `q`-power groups and integer-total decoding. |
| Bounded offsets | Offsets 7 or 1 on inputs `≡ 1` or `3 (mod 4)` give `3x + d ≡ 2 (mod 4)`, so every step is odd and grows by `> 3/2`. This breaks (3). D17 Thm 17.14 separately shows that labeled root trees cannot decide coverage. |

**Theorem M, row by row:**

| Class | Status here |
|---|---|
| F0 | The alphabet, carry decoding and group orders are specific. No conclusion for general periodically linear maps. |
| F1 | Finite or profinite tests still see sign-conjugate points. The quadratic examples add local countermodels. |
| F2 | The pressure proof uses unbounded precision. Fixed-depth certificates cannot rule out distant edits. |
| F3 | A variable offset breaks (3) (steering control). |
| F4 | An exponentially accurate count does not exclude one exceptional component. (2) is used only after a separate uniform lower bound. |
| F5a | The cycle identity holds on all rational word solutions. Lattice divisibility is retained. |
| F5b | The §9.2 ceiling depends on the circuit count. |
| F6 | Testing `⋃A_k ⊇ ℕ_{>0}` restates the target, and (1) does not perform it. |
| F7 | Sum entropies are averaged over slopes. There is no pointwise detection of a missing residue. |
| F8 | Inverse multiplicity does not imply forward termination. |
| F9 | The isometry uses exact branch valuation and still transfers to escaping examples. |
| F10 | A switched rule can preserve the observables of a selected tree. |

**Filter:**

| Item | Decision | Remaining issue |
|---|---|---|
| Uniform tilted growth, exact `L*`, `U*` | **PERMANENT THEORY [P]** | No effective convergence rate. |
| Excess branching from a single loop | **FAST-KILL [P]** | The all-odd loop wins only above `z₊`, and exits do not return. |
| Fixed-order sumsets dense in exponent | **FAST-KILL [P,C]** | Positive deficit for every `r`, with root `ρ`. |
| Norm-(2,3) local-law proof package | **FAST-KILL [P,C]** | F11-NF. |
| G1 imaginary global classification | **[H]** | Cycles avoiding the square, or unbounded orbits. |
| G2 real global classification | **[H]** | The `D = 6` strip; pointwise norm divergence for `D = 3`. |
| G3 frozen positive-integer target | **[H]** | No mechanism forces a prescribed start into the 1-tree. |

---

## 12. Errata absorbed (Stage-2 referee)

- **E1** (minor) The normalized model roots in §5 are `1, −1, −5, −17, 187/5`, not `−1/5, 1, 5, −5, −17`. This is harmless, because Theorem 19.A is uniform over all units.
- **E2** (repairable) The Theorem M link in the manuscript pointed to a broken absolute path. It is replaced by the repository-relative links in (M), which add the published locators for `F7–F10`.
- **E3** (repairable) Unpublished internal references are replaced by the published locators D12, D15 and D17. Unrefereed file paths are replaced by self-contained proofs.
- **E4** (minor) §8.1 now concludes the **order** `ℤ[√−2]`, with the conductor argument; previously it said only "the field".
- **E5** (repairable) §4 states the dependency explicitly: `q = 3` is D15 Theorem 15.6, and the `q = 5` equality case uses unit generation of `ℤ/5^J`.
- **E6** (minor) §9.2 records the Matveev hypotheses (`n`, `D`, `A_i`, `B`, `Λ ≠ 0`, real case), the step `(eB₀)^{−E} ≥ (4B₀)^{−E}` and the inequality `1 − √r ≥ (1−r)/2`, and gives the standard locator.
- **E7** (repairable) Lemma 19.1 and Theorem 19.2 now make three implicit steps explicit:
  - the label-subtraction form `H(W|L) = H(W,L) − H(L)` (the flag is not a function of the word);
  - the conditional independence of the tail from the words given the initial cell;
  - the negative-part bound via `E[σ/λ] ≤ 1`.
- **E8** (minor) The manuscript's status line ("separate internal review") is replaced by the Stage-2 status.
- **E9** (minor) The `q = 3` enclosures are tightened by the referee's integer certificates, which nest inside the originals.
- **E10** (repairable) The F11-NF variant that includes (8) is marked as depending on the split-case transfer (§8.2). The base F11-NF does not.
- **E11** (minor) The optimal-slope statement is localized to (W) §12 and restricted to "Haar-a.e. exactly `p_c`", with `x*` as the exception.
- **E12** (minor) In 9.1, "all cycles" is restricted to the cycles encountered from the square.

## 13. Finite-depth observation (not an erratum)

For `(3,1,1)` the local slopes `log₂(|2A_k|/|2A_{k−1}|)` are `0.7366, 0.7365, 0.7358` at `k = 27, 28, 29`. These sit at D17's lower bracket `1 − (log₂3)/6 ≈ 0.7358`, not at the limit `0.7549`. Depths `k ≤ 29` are far below the block scales that the §6.3 construction requires, so this neither supports nor contradicts (13). The limit rests on the proof alone.

## Reproduction

All jobs run under `ulimit -v 240000` and `timeout 12s` per binary.

**Original bundle** (bellman / compact / phases / exact / imaginary / real scripts, with a `replay.sh` job list). Its outputs `b3`, `p3`, `p5`, `exact.txt`, `imag1.txt`, `imag2.txt` and `real.txt` were regenerated **byte-identically**. The `q = 5` checkpointed sweeps reproduce brackets inside the tabulated intervals.

**Independent referee code:**
- **Spectrum.** Long-double and `__float128` nested solvers for (12), (14) and (15), plus a ridge solver for D17 (15).
- **`q = 3` Bellman.** Full-state power iteration in double precision. The certificate step converts the vector to 52-bit integers and evaluates exact `__int128` Collatz–Wielandt ratios.
- **`q = 5` Bellman.** Full-state certificates at `h = 10`. Eligible-parent discounted-operator certificates at `h = 11, 12`, with a `10^{−9}` outward margin.
- **Counts and identities.** Exact path counts and polynomial renewal identities.
- **Censuses.** The `ℤ[√−2]` census uses Brent cycle detection with 128-bit norms. The real census uses exact radical sign tests.
- **Algebra and controls.** Exact `ℤ[w]` order and parity-word checks, field brute force, the controls, and the Matveev arithmetic.

Totals: 2,849 exact algebraic/combinatorial checks with 0 failures; 5 × 1,002,001 census starts matched; 8/8 spectrum entries matched; 12/12 Bellman enclosures consistent.
