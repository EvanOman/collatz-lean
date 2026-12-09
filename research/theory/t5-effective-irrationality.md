# T5 · Effective irrationality and linear forms in two logarithms

The declarations below live in `Collatz.Theory.EffectiveIrrationality`. All logarithms are natural. Throughout, an exponent on `|qα − p|` gains one when converted to an exponent on `|α − p/q|`.

## Two logarithms and closed circuits

For every integer S and every integer K ≥ 1, the module proves both lower bounds

$$
|S\log 2-K\log 3| \ge \max\!\left(\frac{1}{10^{28200}K^{22}},\;\frac{1}{10^{1300}K^{600}}\right).
$$

| Declaration | Result |
| --- | --- |
| `two_log_power_bound_twenty_two_int` | Exponent 22, all signed numerators. The natural-input version is `two_log_power_bound_twenty_two`. |
| `two_log_power_bound_int` | Exponent 600 with the larger prefactor $10^{-1300}$. The natural-input version is `two_log_power_bound`. |
| `polynomial_linearFormBound_twenty_two`, `polynomial_linearFormBound` | Both estimates instantiate the exact Wave 3 positive-gap interface. |
| `log_three_div_log_two_exponent_23` | $\lvert\log_2 3-p/q\rvert\ge 10^{-28200}q^{-23}$ for every integer p and positive integer q. |

The circuit applications use the exponent-600 estimate. Its larger prefactor gives a convenient comparison starting at ten million odd updates.

| Circuit theorem | Input and conclusion |
| --- | --- |
| `steiner_one_circuit_trivial` | A positive closed raw orbit with odd offsets exactly `List.range k` for k > 0 starts at 1. |
| `steiner_one_circuit_unconditional` | On the raw clock, if n > 0, k > 1, the odd offsets are `List.range k` and the half count is k+e, then `Collatz.iter t n ≠ n`. |
| `two_circuit_exclusion_unconditional` | A closed `CircuitPath x cs x` of length two has x = 1. |
| `five_circuit_exclusion_unconditional` | A nonempty closed `CircuitPath x cs x` of length at most five has x = 1. |

The existing lower cutoffs are enough to start the exponential-versus-polynomial comparison. Wave 2 gives k ≥ 10,590,737 and n+1 ≥ 2^k. The exact circuit equation then forces the positive log gap below 1/n. For up to five circuits, Wave 3 gives K above its 30-digit cutoff and every valley v satisfies v+1 ≥ 2^⌊K/16⌋. Its upper bound on the gap is the circuit count divided by the common valley floor. The numerical comparison in `reciprocal_height_le_powerFloor` accounts for the prefactor as well as the exponent.

## Why the polynomial bound holds

Write x = log(8/6) and y = log(9/8). Then log 2 = 2x+y and log 3 = 3x+2y. In the possible cancellation range, S log 2 − K log 3 = (2S−3K)x − (2K−S)y. Outside that range there is an elementary constant lower bound. The case split and integer extension are in `two_log_power_transfer` and `two_log_integer_extension`.

The common Laurent kernel is

$$
H(t)=\frac{(t-6)^6(t-8)^4(t-9)^3(t-7)}{t^6}.
$$

Integrate $H(t)^{2i}(t-8)/t$ on [6,8] and [8,9]. The integrals have opposite signs. Put $d_i=\operatorname{lcm}(1,\ldots,16i+1)$. The coefficient of the log in both cleared integrals is the same integer.

| Declaration | Guarantee |
| --- | --- |
| `laurent_integral_cleared`, `laurent_power_endpoint_dvd` | Exact evaluation with one logarithm and an integer correction. An integral rescaling at an endpoint propagates through powers. |
| `twoLogNumerator_rescale`, `twoLog_approximants` | The rescalings at 6, 8 and 9 supply shared integer coefficients and both error identities. |
| `twoLogKernel_abs_le` | On the entire interval [6,9], $4^8\lvert H(t)\rvert\le9/10$. A grid of rational interval enclosures proves the inequality between grid points as well as at them. |
| `twoLogMoment_scaled_upper`, `twoLogMomentRight_lower` | The cleared errors have magnitude at most $8(81/100)^i$. Integration on [33/4,17/2] gives a lower bound of $(1/144)(1/20000000)^{2i}$ on the right integral. |
| `twoLogCoeff_bound` | The common coefficient has magnitude at most $40(4^{16}10^{28})^i$. |
| `effective_two_log_of_simultaneous` | A nonzero integer combination of the approximating numerators has absolute value at least one. If that combination vanishes, the opposite residual signs and the right-hand lower bound give separation. |

The geometric estimates make the index needed for a given height logarithmic in K. For the exponent-600 estimate the proof rounds the coefficient base up to $10^{38}$ and the inverse lower-error base up to $10^{15}$, then uses $(100/81)^{11}\ge10$.

The exponent-22 proof also uses $d_n\le 4^{2000}3^n$ at every index and $2^n\le d_n$ for $n\ge7$, where here $d_n$ denotes the LCM up to n. The resulting decay rate is $\rho=120$, the coefficient base is $5\cdot10^{35}$ and the inverse lower-error base is $7\cdot10^9$. Outward rounding gives the explicit prefactor $10^{-28200}$.

## Single logarithms, denominator bounds and Padé integrals

`effective_irrationality_of_sequence` takes integer rows, errors bounded by $C_1/\rho^i$, coefficients bounded by $C_2Q^i$, and nonzero consecutive determinants. With $\mu=\log Q/\log\rho$, it returns the all-height prefactor $1/[2 C_2 Q^2 \max(1,2C_1)^\mu]$ for $|q\alpha-p|$. The theorem allows every signed integer p and every integer q ≥ 1.

`polynomial_affine_integral_cleared` and `shiftedLegendre_affine_integral_cleared` clear the integral on [0,1] against an arbitrary positive integer affine denominator a+b·x by the multiplier $d_n b^{n+1}$. They give the integer coefficient of $\log(1+b/a)$ and the integer correction explicitly. `shiftedLegendre_integral_cleared` specializes to Mathlib's shifted Legendre polynomial and makes both the integer correction and the log coefficient explicit. `shiftedLegendre_integral_eq_remainder` identifies the integral with the positive Rodrigues remainder. The integer parameter a in the cleared formula gives the log of (a+1)/a, including a=1 and a=2. `lcmUpto_le_four_pow` proves the uniform denominator estimate by a binomial divisibility argument.

| Declaration | Linear-form exponent | Prefactor |
| --- | --- | --- |
| `effective_log_two` | $\log(816/35)/\log(625/429)\approx8.369$ | $1/(2Q^2 2^\mu)$, $Q=816/35$ |
| `effective_log_three_halves` | $\log(198/5)/\log(2500/1011)\approx4.063$ | Same formula with $Q=198/5$ |

**The sharp fully effective log 2 theorem is `effective_log_two_rational`.** Define

$$
D=4^{2000},\quad Q=3^{20}(3+7/5+10/7)^{18}(17+6(7/5)+6(10/7))^2,
\quad \rho=\frac{260000000^2}{3^{20}},\quad \mu=\frac{\log Q}{\log\rho}.
$$

For every integer p and every integer q ≥ 1, it gives
$|\log 2-p/q|\ge c q^{-(1+\mu)}$ with
$c=1/(2D Q^2\max(1,2D)^\mu)$. The theorems `sharpPrefactor_pos` and `sharpExponent_lt` prove $c>0$ and $1+\mu<4.63$. The exponent is approximately **4.620541**. The kernel is $E^9(6E-1)$, with $E=3-t-2/t$ on [1,2]. Its even powers give positive remainders. The elementary Hanson-type estimate `lcmUpto_le_const_three_pow` bounds $d_n$ by $D3^n$ for every n, including small indices.

For log(3/2), `log_three_halves_effective_exponent_lt_four` gives an explicit all-height rational-approximation exponent of approximately **3.842459**. It uses $Q=29.7$, $\rho=10000/3033$, and the same formula for $D$, $\mu$ and $c$.

`log_two_irrationality_measure_lt_463_100` additionally gives an ordinary rational-approximation exponent of about 4.626718. Its positive prefactor uses the prime number theorem through `Nat.tendsto_log_lcmUpto_div_atTop`. The witness in this particular proof has no numerical cutoff. Alladi and Robinson developed the classical Legendre construction. [Legendre polynomials and irrationality](https://doi.org/10.1515/crll.1980.318.137)

## Independent Gelfond route and finite certificate

`Gelfond.bitLength_gap` bounds the absolute form below by $\exp(-10^{15}b^6)$ for every K ≥ 1, where $b=\max(333,1+\lfloor\log_2 K\rfloor)$. The argument uses an auxiliary exponential polynomial, Hermite interpolation, higher-order Schwarz estimates, an integer vanishing test and a Vandermonde determinant. `Gelfond.effMeasure100` also gives Marshall's $\exp(-K/2^{80})$ floor from $K=10^{100}$ onwards.

`log_two_log_three_finite_gap` gives $10^{-101}$ up to $K=10^{100}$ for any integer S. The proof encloses small logarithms by rational Taylor arithmetic and certifies one coprime approximant whose denominator exceeds the whole range. `unconditional_linearFormBound` joins a weakened finite floor to the large-height Gelfond bound.

The Gelfond sections adapt five files from Lee Marshall's repository. The project namespace and Lean APIs were updated, the unrelated cycle interface was omitted, and the parameter proof was generalized to expose the bit-length tolerance. The original proof uses complex analysis. The separate Laurent-polynomial proof above uses real interval integrals. [Pinned Gelfond source](https://github.com/LeeMarshall1113/collatz-m-cycles/tree/4c5dfafd793e408578ef41d1608aee876587e40d/Collatz/Gelfond)

## Verification

The command `lake env lean Collatz/Theory/EffectiveIrrationality.lean` exited 0 with zero errors and zero warnings under Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The closing audit printed **172 reports for 172 public theorems**. Their transitive axiom union was exactly `propext`, `Classical.choice` and `Quot.sound`. The file contains no proof placeholders or custom axioms. To use it in another module, import `Collatz.Theory.EffectiveIrrationality`.

<details>
<summary>Upstream NOTICE</summary>

```text
collatz-m-cycles
Copyright 2026 Justin Alick (original work).
Modifications and additions 2026 by Lee Marshall (generated with Claude, Anthropic), under the same license.

This product includes software developed by Justin Alick:
  collatz-m-cycles-101-lean, https://github.com/justinalick/collatz-m-cycles-101-lean
  (commit d189594, "Lean proof: no nontrivial Collatz cycle has 101 or fewer local minima"),
  licensed under the Apache License, Version 2.0. Copyright (c) Justin Alick. The upstream repository
  carries the unmodified Apache-2.0 LICENSE text and names Justin Alick as its author, but has no
  per-file copyright headers; the copyright line above is taken from that attribution (an inference; please correct it if Mr. Alick states otherwise).

This product also builds on mathematical results of C. Hercher (J. Integer Seq. 26 (2023), Art. 23.3.5),
J. Simons and B. de Weger (Acta Arith. 117 (2005)), G. Rhin (Progr. Math. 71 (1987)) and D. Bařina
(J. Supercomput. 81 (2025)); these are cited, not redistributed.

STATEMENT OF CHANGES (Apache License 2.0, section 4(b))

This repository is a derivative work of the upstream repository above. The upstream commit is kept in the
git history unmodified; all later commits are changes made by Lee Marshall, with the new code and text
generated by Claude (Anthropic) under his direction. The changes relative to upstream commit d189594 are:

  1. Added Lean modules: ThreeRiseCheck, MCycleSteps3, MCycleChain3, ThreeRiseSplit, MCycleThreeRise105,
     MCycleThreeRiseN203, MCycleThreeRiseN325_*, MCycleGrid3_*, TwoRiseCheck2, TwoRiseCheck3, WalkSplit,
     TwoRise2_*, MCycleTwoRise102, MCycleTwoRise103, MCycleGrid102 ... MCycleGrid111, MCycle102 ... MCycle111
     (with their *Def, *Shapes, *Walk*, *Certs*, *Data modules), LogTwoThreeBounds80, MCycleChain3D, BenchKernel.
     These prove, from the same two hypotheses as upstream, that every nontrivial positive Collatz cycle has at
     least 112 local minima (Collatz.no_111_cycle_2_71), extending upstream's bound of 102.
  2. Modified: Collatz.lean (added imports of MCycle102, MCycle103, MCycle111); scripts/Statement.lean (added
     statements main_statement_102 ... main_statement_111 and updated the header comment);
     .github/workflows/lean.yml (manual trigger only, longer timeout); README.md (rewritten).
  3. Added scripts and data: scripts/build_serial.py; research/scripts/mcycle103_split, mcycle105,
     mcycle107, mcycle109 and research/scripts/lean127 (generators of the new Lean modules); AXIOM_AUDIT.txt; METHOD.md; computed/
     (Python programs and certificate summaries for the computed extension to m <= 127).
  4. Upstream files not listed above are unchanged.

The added and modified files are licensed under the Apache License, Version 2.0, like the rest.
```

</details>

<details>
<summary>Upstream LICENSE</summary>

```text
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
```

</details>
