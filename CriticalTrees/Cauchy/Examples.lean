module

public import CriticalTrees.Cauchy.ExamplesExistenceLogPower
public import CriticalTrees.Cauchy.ExamplesQuantileLogPower
public import CriticalTrees.Cauchy.ExamplesQuantileIteratedLog

/-! # The first two explicit Cauchy examples

Source: `cauchy_revision.tex`, lines 338–352 and 909–927 (A07).
The ten targets passed independent early statement review in
`docs/source-reviews/examples-early-review.md` in the coordinator checkout.

## Example 1

For `β > 0` and the actual coefficient equivalent
`localMassCoefficient μ n / (β * (Real.log n) ^ (-1 - β)) → 1`:

* `example1_ellStar`: `ellStar μ x / (Real.log x) ^ (-β) → 1` for real `x`.
* `example1_scaleIntegral`: the actual integral scale is asymptotic to
  `(Real.log x) ^ (1 + β) / (1 + β)`.
* `example1_centering`: for every increment quantile, the centering is
  asymptotic to `n / (Real.log n) ^ β`.
* `example1_heightScale`: for every offspring quantile, the height scale is
  asymptotic to `(Real.log n) ^ (1 + β) / (1 + β)`.
* `example1_exists`: such a critical local-Cauchy law exists for every `β > 0`.

## Example 2

Iteration zero is the identity, and iteration one is the logarithm. The
coefficient `iteratedLogCoefficient k x` is the reciprocal square of the
`k`th logarithm times the product of reciprocal logarithms numbered one through
`k - 1`. This is exactly the source profile; there is no free witness in the
coefficient-asymptotic hypothesis. For `k ≥ 2`:

* `example2_ellStar`: the residual scale is asymptotic to
  `(iteratedLog k x)⁻¹` for real `x`.
* `example2_scaleIntegral`: the actual integral scale is asymptotic to
  `Real.log x * iteratedLog k x`.
* `example2_centering`: for every increment quantile, the centering is
  asymptotic to `n / iteratedLog k n`.
* `example2_heightScale`: for every offspring quantile, the height scale is
  asymptotic to `Real.log n * iteratedLog k n`.
* `example2_exists`: such a critical local-Cauchy law exists for every `k ≥ 2`.

## Proof route and scope

The analytic tail sum/integral comparisons include the endpoint error and
stability under summable ratio-equivalent perturbations. Real cutoffs are
handled by the exact ceiling identity for the actual first tail moment.
The existing Abelian equivalent gives the residual scale. Integral scales use
the integral-ratio theorem; in Example 2 the primitive `log x * iteratedLog k x`
has a derivative asymptotic to the reference density. The quantile conclusions
use the established far-cutoff comparison and logarithmic scale orders.

The existence construction realizes the coefficient exactly beyond a finite
cutoff, adds the excess first moment at zero, and completes the mass at one.
The local-Cauchy witness is adjusted on the bounded initial interval, with
measurability, positivity, and slow variation proved separately.

Only the first two examples are covered here. The third profile, its polynomial
expansion, and endpoint sensitivity in the full A07 group remain outside scope.
-/

@[expose] public section

namespace CriticalTrees.Cauchy

end CriticalTrees.Cauchy
