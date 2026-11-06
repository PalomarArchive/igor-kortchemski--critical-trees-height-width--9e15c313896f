# Completion audit: printed proof of `thm:critical_short_trees0`, Q01 assertions — 6 November 2026

Reviewer: Claude Sonnet subagent, author of none of the code. No forbidden tokens; all main
exports depend only on `propext`, `Classical.choice`, `Quot.sound`.

1. **PASS.** `Optimality.critical_short_wide_printed` has exactly the statement of
   `critical_short_wide`; its proof follows the source (skew reduction to the hub vector,
   AD22 stochastic order, uniform composition / stars and bars, $\sqrt f$ reduction, width ≥ max
   degree). Deviations: weak composition of $n-\Delta-1$ (R8, $+1$ in the tail threshold); no
   $f=o(n)$ WLOG needed; union bound instead of "expected number of long parts"; width bounded by
   the original tree's max degree (fixes a notation slip).
2. **PASS.** `Optimality.criticalShortWideLimits_iff_probability_orders` is the "Equivalently"
   claim of open-question item 1 (limits along admissible sizes).
3. **PASS.** `Cauchy.example1/2_heightWidthProduct_isTheta` ($\Theta_{\mathbb P}(n\ln n)$, item 3) and
   `example3_heightWidthProduct_isLittleO` ($o_{\mathbb P}(n\ln n)$, stronger than the deterministic
   claim at ~975).
Also merged after this audit: `Cauchy.exists_survival_ratio_bound_derivativeRoute` (printed proof
of `lem:1`, finding R14), axioms checked in the final batch.
