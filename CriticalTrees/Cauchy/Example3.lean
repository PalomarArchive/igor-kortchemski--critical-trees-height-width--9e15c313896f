module

public import CriticalTrees.Cauchy.Example3Quantiles

/-! # The third explicit Cauchy example, with correction R7

Source: `cauchy_revision.tex`, lines 352–358, 928–934, and the product at line 969.
The corrected statements and refutations passed independent early review in
`docs/source-reviews/example3-early-review.md` in the coordinator checkout.

The source coefficient is retained exactly as `example3Coefficient β x`:
`((1 - β) / β) * (Real.log x) ^ (-β) * Real.exp (-(Real.log x) ^ β)`.
For `0 < β < 1`, the actual local coefficient equivalent implies:

* `example3_ellStar`: the residual is equivalent to `example3Residual β x`,
  namely `((1 - β) / β ^ 2) * (Real.log x) ^ (1 - 2 * β) * Real.exp (-(Real.log x) ^ β)`.
* `example3_scaleIntegral`: the integral scale is equivalent to `example3Scale β x`,
  namely `(β / (1 - β)) * (Real.log x) ^ β * Real.exp ((Real.log x) ^ β)`.
* `example3_ellStar_div_printed_tendsto_zero`: the ratio to the printed residual
  equivalent tends to zero. `example3_ellStar_not_printed_equivalent` explicitly
  rules out a limit of one.
* `example3_scaleIntegral_div_printed_tendsto_atTop`: the ratio to the printed
  integral-scale equivalent diverges. `example3_scaleIntegral_not_printed_equivalent`
  explicitly rules out a limit of one.
* `example3_centering_mul_scaleIntegral`: for every step quantile, the product
  is equivalent to `(n / β) * (Real.log n) ^ (1 - β)`, as at source line 969.
* `example3_centering_mul_scaleIntegral_isLittleO`: each such product is little-o
  of `n * Real.log n`.
* `example3_heightScale`: every offspring-quantile height is equivalent to the
  corrected profile `example3Scale β` evaluated at the centering from any step
  quantile. Both quantifiers are explicit.
* `example3_exists`: every exponent in `(0, 1)` is realized by a critical local
  Cauchy law with the prescribed actual coefficient equivalent. The construction
  chooses a large cutoff so its first-moment tail is below one, and realizes
  the coefficient exactly beyond that cutoff.

The tail proof uses logarithmic substitution, stretched-exponential
integrability, L'Hôpital, and the integral test, including the endpoint error.
The actual-law bridge uses summable tail comparison and slow variation to pass
from natural to real cutoffs. The integral-scale proof uses the corrected
primitive's derivative, which is the reciprocal residual integrand times
`1 + (Real.log x) ^ (-β)`. The two corrected comparison profiles have product
exactly `(1 / β) * (Real.log x) ^ (1 - β)` above one, explaining why the printed
product survives both individual errors.

The optional comparison of height with `scaleIntegral μ n` is not formalized.
The source's height equivalent using just `exp ((Real.log b_n) ^ β)` is false by
an unbounded factor; it and the printed polynomial expansion remain unformalized.
-/

@[expose] public section

namespace CriticalTrees.Cauchy

end CriticalTrees.Cauchy
