# CSR metric correction: adversarial checks

**KILLED: the unrestricted exceptional-fraction inference.** Take $K=L$ and $J^*\ge K/2+2$. Every free window is a singleton. The exceptional fraction at threshold $e^{-0.03N}$ is one for $N>0$, whereas $CL^{3/2}e^{-0.03N}\to0$. The original first-moment bound is not contradicted: its binomial denominator can be exponentially small.

**Paper argument, not Lean-checked.** The [replacement](csr-metric.md) reweights at $p=K/L$ and changes the retained rows when $p>0.9$. Using $G\ge4$ everywhere would give only order $r^2/L$ in the dense exponent. Losing a factor $L$ in the rotation count would also spoil uniformity for slowly growing $r$. A final unpaired free index is included in the lower bound but not used for cancellation. The shorter grid uses a Fejér lower bound, not full-period orthogonality.

**COMPUTATIONAL_EVIDENCE.** Run `python3 scripts/contrib/evanoman_w1_csr_metric.py` from the repository root. It checks 1,102,094 candidate words in 105 slices through $L=22$, including all-ones and one-zero words. It tests rotation counts, window multiplicities, truncation, the exact rational gap-product comparison and conditioning constants. Independently, actual iterates through $L=12$ check the parity bijection and modular phases for offsets $+1,-1,+5$. These finite checks do not certify the asymptotic estimates.

**OPEN_OBSTRUCTION.** The upper bound is unchanged by negating all phases; the lower argument uses only positivity of a kernel. Neither distinguishes the cycling control $3n-1$. An exceptional set can contain every prescribed target frequency. This correction does not verify a pointwise CSR hypothesis, exclude cycles or rule out divergence.
