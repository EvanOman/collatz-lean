# T1 · Valuations, orders, and the odd-denominator localization

From a fresh checkout, `lake build Collatz.Theory.ValuationsAndOrders` prepares the module for a standalone Lean file.

```lean
import Collatz.Theory.ValuationsAndOrders

open Collatz.Theory

example : multiplicativeOrder 2 81 = 54 :=
  ord_two_mod_pow_three (k := 4) (by decide)

example : padicVal 3 81 = 4 :=
  (padicVal_eq_iff (by decide : 2 ≤ 3) (by decide : 0 < 81)).2 (by decide)

#eval DyadicRat.modPowTwo 3 (DyadicRat.mk ⟨-1, 3, rfl⟩)  -- 5
#eval crtTwoThree 3 2 6 8                               -- 62
```

## Valuations and lifting the exponent

`padicVal p n` repeatedly divides a positive natural by `p ≥ 2`. It returns zero at `n = 0` and for bases below two. `padicValInt p z` applies the same function to `z.natAbs`. `IsPrime p` means `2 ≤ p` and every divisor of `p` is either one or `p`.

| Task | Public API |
| --- | --- |
| Extract the maximal power and indivisible cofactor | `padicVal_factor`, `pow_padicVal_dvd`, `not_pow_succ_padicVal_dvd` |
| Prove an exact valuation or test divisibility | `padicVal_eq_iff`, `padicVal_dvd_iff`, `padicVal_eq_of_factor` |
| Evaluate products and powers | `padicVal_mul`, `padicVal_pow` for primes, `padicVal_self_pow` for any base at least two |
| Bound a sum or evaluate it at distinct valuations | `min_padicVal_le_add`, `padicVal_add_eq_min`, `min_padicValInt_le_add`, `padicValInt_add_eq_min` |
| Use signed divisibility and arithmetic | `pow_padicValInt_dvd`, `not_pow_succ_padicValInt_dvd`, `padicValInt_dvd_iff`, `padicValInt_eq_iff`, `padicValInt_mul`, `padicValInt_pow` |

The finite zero convention matters. Maximality and the product law use nonzero inputs. Distinct-valuation equality also uses nonzero summands. The natural ultrametric inequality is unconditional for bases at least two. The signed inequality requires a nonzero sum because, for example, $2+(-2)=0$.

All four LTE formulas have a natural version and a signed version with the suffix `_int`. Each takes a positive natural exponent.

| Theorem | Hypotheses and conclusion |
| --- | --- |
| `lte_odd_prime_sub` | For prime $p\ge 3$, $p\mid a-b$, $p\nmid a$, the valuation of $a^n-b^n$ is $v_p(a-b)+v_p(n)$. |
| `lte_odd_prime_add` | For prime $p\ge 3$, odd $n$, $p\mid a+b$, $p\nmid a$, the valuation of $a^n+b^n$ is $v_p(a+b)+v_p(n)$. |
| `lte_two_sub_of_four_dvd` | For odd $a$ and $4\mid a-b$, the valuation of $a^n-b^n$ is $v_2(a-b)+v_2(n)$. |
| `lte_two_sub_of_even` | For odd $a,b$ and even $n$, the valuation of $a^n-b^n$ is $v_2(a-b)+v_2(a+b)+v_2(n)-1$. |

Natural differences take `b < a`. Signed differences take `a ≠ b`, signed sums take `a+b ≠ 0`, and the signed even-exponent formula takes both. For example, $a=b=1,p=n=3$ would give $0=1$ in difference LTE under the finite convention. The proof factors a difference of powers by its geometric sum. Expanding that sum distinguishes exponents coprime to $p$ from multiplication of the exponent by $p$. The even-exponent proof applies the modulo-four theorem to the squared bases.

## Powers of two and Collatz denominators

- `padicVal_three_two_pow_even_sub_one k` proves $v_3(2^{2\cdot 3^k}-1)=k+1$. `padicVal_three_two_pow_add_one k` proves $v_3(2^{3^k}+1)=k+1$. Both include $k=0$.
- For $k>0$, `two_pow_mod_pow_three_eq_one_iff` rewrites $2^n\bmod 3^k=1$ as $2\cdot 3^{k-1}\mid n$, including $n=0$. `ord_two_mod_pow_three` identifies the least positive exponent. `two_generates_mod_pow_three` gives an exponent strictly below it for any $c$ with `Nat.gcd c 3 = 1`. The proof counts the distinct powers against the residues of the forms $3j+1$ and $3j+2$.
- `padicVal_collatz_denominator` uses integer subtraction. For $g=\gcd(k,S)$ and an odd prime dividing $2^{S/g}-3^{k/g}$, it proves $v_p(2^S-3^k)=v_p(2^{S/g}-3^{k/g})+v_p(g)$. Either sign of the difference is covered.

## Fractions, modular reduction, and CRT

`OddFraction` stores `num : Int`, `den : Nat`, and `odd_den : den % 2 = 1`. `DyadicRat.mk_eq` identifies equality in the quotient with cross multiplication. Under `DyadicRat`, use `ofInt`, `+`, `-`, and `*`. The `Lean.Grind.CommRing` instance supplies the ring laws. All operations below respect equality of fractions.

| Task | Public API and guarantees |
| --- | --- |
| Inspect parity or halve exactly | `isOdd`, `parity_mk`, `half x h` for `h : ¬ isOdd x`. `two_mul_half` recovers the input. `half_eq_iff` characterizes the unique answer. |
| Apply the accelerated affine map | `affineStep q d hq hd x` takes odd integer parameters. `two_mul_affineStep` gives $2T(x)=qx+d$ on odd inputs and $2T(x)=x$ on even inputs. |
| Reduce modulo $2^m$ | `modPowTwo m x` is the computable least residue. `modPowTwo_spec` clears the denominator. `modPowTwo_add`, `modPowTwo_mul`, and `modPowTwo_ofInt` give the homomorphism laws. `reducePowTwo` gives the same map into `Fin (2^m)`, with negation and subtraction laws. `isOdd_iff_modPowTwo_one` connects parity to reduction. |
| Reduce at another positive modulus | `modOddCoprime M x h` requires `[NeZero M]` and `h : Admissible M x`, a representative with denominator coprime to $M$. Use `admissible_mk` to supply one. `modOddCoprime_mk` rewrites the abstract, choice-based map to executable `reduceRep`. The `_spec`, `_add`, `_mul`, `_neg`, and `_ofInt` theorems give its residue and ring laws. |
| Combine two residues | In `Collatz.Theory`, `crtTwoThree a b r s` returns the unique solution below $2^a3^b$. `crtTwoThree_spec` gives its bound and both projections. `crtTwoThree_unique` identifies any bounded solution. `crt`, `crt_spec`, `crt_unique`, and `mod_mul_eq_iff` handle general coprime moduli. |

Admissibility belongs to the quotient element. For example, $1/3=5/15$ reduces modulo five through the first representation, while $1/3$ has no residue modulo three because $3x=1\bmod 3$ has no solution. `bezoutCoeffs`, `bezout_spec`, and `bezout_inverse` supply the extended Euclidean algorithm and its inverse identity for reduction and CRT. Both power-of-two reduction and CRT include exponent zero.

## Verification

Lean 4.36.0 accepts `lake env lean Collatz/Theory/ValuationsAndOrders.lean`. The module imports only `Std`. Its final axiom inventory covers all 94 explicitly declared public theorems and the fraction setoid and commutative ring instances. The only axioms reported are `propext`, `Classical.choice`, and `Quot.sound`. The module contains no proof placeholders or project axioms.
