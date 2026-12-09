# T2 · Continued fractions and combinatorics on words

Import `Collatz.Theory.ContinuedFractionsAndWords` and open `Collatz.Theory`. The module depends only on `Std`. A consumer building with Lake can import it directly. To prepare a standalone file for `lake env lean`, first run `lake build Collatz.Theory.ContinuedFractionsAndWords`.

```lean
import Collatz.Theory.ContinuedFractionsAndWords

open Collatz.Theory

example : 2^1054 < 3^665 ∧ 3^306 < 2^485 := log23_bracket_665_306
#eval christoffelWord 5 8  -- [0, 1, 0, 1, 1]
```

## Continued fractions

`cfNum a n` and `cfDen a n` are the numerator and denominator of $[a_0;\ldots,a_n]$. At index zero the pair is $(a_0,1)$. At index one it is $(a_1 a_0+1,a_1)$. All comparisons of fractions use natural cross products.

| Operation | Theorems and hypotheses |
| --- | --- |
| Advance one convergent | `cfNum_recurrence`, `cfDen_recurrence` express index $n+2$ in terms of $n+1$ and $n$. |
| Obtain a determinant or reduce a fraction | `cf_determinant` gives $p_{n+1}q_n-p_nq_{n+1}=(-1)^n$ in `Int`. `cf_det_even` and `cf_det_odd` give the two natural-number forms. `cf_coprime` gives $\gcd(p_n,q_n)=1$. All four allow zero coefficients. |
| Compare denominators | Given `∀ n, 0 < a (n+1)`, use `cfDen_pos`, `cfDen_le_succ` and `cfDen_lt_succ`. The last starts with $q_1<q_2$. By `cfDen_first_lt_iff`, $q_0<q_1$ exactly when $a_1>1$. `cfDen_lt_of_lt` handles arbitrary indices under the corresponding hypotheses. |
| Order the convergents | Under the same positivity hypothesis, `cf_even_increases` and `cf_odd_decreases` compare successive convergents of each parity. `cf_even_lt_odd` compares any even index with any odd index. |

### Denominator bounds and best approximation

For neighbors $p/q<P/Q$ with $Pq-pQ=1$, `farey_denominator_minimal` gives $B\ge q+Q$ for every fraction $A/B$ strictly between them. The mediant $(p+P)/(q+Q)$ attains that bound by `farey_mediant_inside`.

The best-approximation theorems compare **errors of the second kind**. For a target $x$ bracketed by adjacent convergents, every integer competitor $A/B$ with $0<B<q_{i+1}$ satisfies $|q_i x-p_i|\le |Bx-A|$. Ordinary fraction distance has a different behavior. For example, $5/3$ is closer to $\log_2 3$ than $3/2$ is, even though the next convergent has denominator $5$. Their midpoint is $19/12$, and $2^{19}<3^{12}$.

| Target | API |
| --- | --- |
| A rational $r/s$ | `rational_bracket_best_approximation` compares `Int.natAbs` of the two errors after multiplication by $s$. Either endpoint orientation is accepted. |
| A logarithm $\log_b d$, $b>1$ | `PowerBracket` records the endpoint comparisons using powers. `power_bracket_best_approximation` accepts a determinant of either sign, and `cf_power_best_approximation` supplies it from the coefficient stream. |
| A target specified by an order predicate | `unimodular_best_approximation` works with a predicate on integer pairs that contains zero and is closed under addition. For a lower first endpoint, take $C(a,b)$ to mean $bx-a\ge0$. |

`MultiplicativeErrorLE u v U V` cross-multiplies the comparison of $\max(u,v)/\min(u,v)$ with $\max(U,V)/\min(U,V)$. For $u=b^p$ and $v=d^q$, the first ratio is $b^{|q\log_b d-p|}$. All comparisons in the logarithm API evaluate using integer arithmetic.

### Exact certificates for $\log_2 3$

`log23Prefix` is `[1, 1, 1, 2, 2, 3, 1, 5, 2, 23]`. `log23_convergents` evaluates its successive truncations to $1/1, 2/1, 3/2, 8/5, 19/12, 65/41, 84/53, 485/306, 1054/665, 24727/15601$. The certified indices for `log23Convergent` are $0$ through $9$.

For `i : Fin 10`, `log23_convergent_brackets i` proves $2^p<3^q$ at even indices and $3^q<2^p$ at odd indices. `log23_mediant_brackets i` gives the opposite strict inequality at $(p+r)/(q+s)$, where $r/s$ is the preceding convergent (use $1/0$ at index zero). These endpoints bound the interval of numbers having the given continued-fraction prefix. In particular, the digit $23$ is certified by the power comparison at the mediant as well as the comparison at $24727/15601$.

`log23_best_approximation` packages the certificates for all nine adjacent pairs. For example, the bound from $485/306$ applies to every positive competing denominator below $665$.

```lean
set_option exponentiation.threshold 1100 in
example {A B : Nat} (hB : 0 < B) (hsmall : B < 665) :
    MultiplicativeErrorLE (2^485) (3^306) (2^A) (3^B) :=
  log23_best_approximation 7 (by decide) hB hsmall
```

## Mechanical and Christoffel words

`mechCum k S j` is $\lfloor jS/k\rfloor$, and `mechGap k S j` is the increment from $j$ to $j+1$. The gap, balance and periodicity theorems take `0 < k` and allow any natural $S$.

| Task | Theorem |
| --- | --- |
| Bound the height, or change the origin | `mechCum_discrepancy` bounds $jS$ between $kA_j$ and $k(A_j+1)$. `mechCum_add` gives the intercept $(iS)\bmod k$ after shifting to $i$. |
| Compute one gap or a window sum | `mechGap_two_values` gives $\lfloor S/k\rfloor$ or its successor. `mechGap_sum` telescopes any length-$t$ sum to $A_{i+t}-A_i$. `mechCum_factor_height` computes the one possible carry from the endpoint residues. |
| Compare two windows | `mechGap_balanced hk S i j t` bounds the sum at $i$ by the sum at $j$ plus one. Swap $i,j$ for the other direction. `mechGap_factor_balanced` gives the same bound directly on `(factor …).sum`. `mechGap_period` gives period $k$. |
| Extract the binary word | `christoffelBit` is the gap of slope $(S\bmod k)/k$. `mechGap_eq_quotient_add_bit` recovers the original gap by adding $S/k$ rounded down. `christoffelBit_binary`, `christoffelWord_length` and `christoffelWord_sum` give letters in $\{0,1\}$, length $k$ and weight $S\bmod k$. |

For $k>1$ and $\gcd(k,S)=1$, `mechCum_one_unit_shift` supplies $0<d<k$ with $dS\equiv1\pmod k$. For every $0\le j\le k$, the shifted height $A_{d+j}-A_d$ equals $A_j$ with the single exception $j=k-d$, where it equals $A_j+1$. For $k=5$ and $S=8$, $d=2$ and the exceptional height is $j=3$. For a known inverse, `mechCum_inverse_shift` and `mechGap_inverse_shift` work at every natural index.

`mechanical_factor_complexity_le hk S t` gives a dictionary of at most $t+1$ gap words at length $t$. `mechanical_factor_complexity_le_with_intercept hk S h t` covers slope $S/k$ at any intercept $h/k$, and `christoffel_factor_complexity_le` covers the binary sequence. These hold for every $k>0$, including unreduced fractions, empty windows and windows longer than a period. As the starting residue increases, each of the $t$ positive prefix heights crosses at most one threshold. Zero and those $t$ thresholds suffice to represent every factor.

## Factor dictionaries and Morse–Hedlund

`factor w i n` reads the $n$ letters of $w$ beginning at $i$ into a list. `factor_eq_iff` converts equality of factors to pointwise equality, `factor_take` extracts a prefix, and `factor_succ` exposes the first letter. `HasFactorBound w n B` supplies a list of at most $B$ words covering the length-$n$ factors at all starts. Duplicate entries are allowed.

- `pigeonhole_repeated_factor` produces $i<j\le B$ with equal length-$n$ factors.
- `morse_hedlund` takes `HasFactorBound w n n` and produces $s,p$ with $p>0$, $s+p\le n$ and `PeriodicFrom w s p`. Thus $s\le n-1$ and $p\le n$ whenever the hypothesis holds. A repeating length-$n$ factor propagates when its right extension is unique. Two different extensions of one prefix let the proof shorten the dictionary and induct on $n$.
- `eventuallyPeriodic_of_factor_bound` returns the simpler `EventuallyPeriodic w`. The alphabet can be any Lean type.
- Conversely, `PeriodicFrom.hasFactorBound` covers every factor length with the first $s+p$ starts. `morse_hedlund_iff` characterizes eventual periodicity by a dictionary of size at most $n$ at some positive length $n$.

### Rotations and Lyndon words

`rot xs r` is left rotation, with offsets taken modulo the word length. `rot_getElem`, `rot_add` and `rot_undo` give the index law, composition and inverse. For a cut into two pieces, `rot_append_length u v` rotates $uv$ to $vu$. `rot_christoffelWord k S d` identifies the rotated finite word with the length-$k$ factor starting at $d$.

`IsPrimitive xs` means that $xs$ is nonempty and every proper positive rotation differs from it. `IsPrimitive.rotate` preserves primitivity, and `IsPrimitive.ne_power` rules out every concatenation of two or more copies of a block. On a linearly ordered alphabet, `exists_minimal_rotation` gives a lexicographically least rotation of any nonempty word. `isLyndon_iff` characterizes Lyndon words as primitive minimal rotations. `IsPrimitive.exists_lyndon_rotation` gives a representative and `IsMinimalRotation.eq_of_rot` gives its uniqueness as a word.

### Wave 2B parity-trajectory bridge

`hasFactorBound_iff_fin_dictionary` converts between lists of letters and dictionaries of functions `Fin m → α`. In Wave 2B the resulting coverage hypothesis reduces directly to `factorAt` coverage. The following derives a numerical lower bound on any proposed dictionary for an injective trajectory.

```lean
import Collatz.Theory.ContinuedFractionsAndWords
import Collatz.Wave2.EscapeObstruction

open Collatz.Theory Collatz.Wave1.AdelicSpectral Collatz.Wave2.EscapeObstruction

example {n m N B : Nat}
    (hinj : Function.Injective (fun i => trajectory i n))
    (hsize : 3^N * (n+1) ≤ 2^(m+N))
    (h : HasFactorBound (fun j => bit j n) m B) : N+1 ≤ B := by
  obtain ⟨D, hlen, hcover⟩ := hasFactorBound_iff_fin_dictionary.mp h
  exact Nat.le_trans (factor_dictionary_growth hinj hsize D (fun i _ => hcover i)) hlen
```

## Verification

`lake env lean Collatz/Theory/ContinuedFractionsAndWords.lean` passes on Lean 4.36.0. The module ends with a `#print axioms` check for each of its 75 public theorems. The union of their dependencies is `propext`, `Classical.choice` and `Quot.sound`. The concrete theorem `log23_bracket_665_306` is axiom-free.
