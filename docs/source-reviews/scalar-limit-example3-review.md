# Completion audit: scalar Cauchy limit and third example — 6 November 2026

Reviewer: Claude Sonnet subagent, author of none of the code. No forbidden tokens; 13 exports
depend only on `propext`, `Classical.choice`, `Quot.sound`.

1. `Cauchy.cauchy_scalar_limit`, `cauchy_scalar_limit_correctedCentering` — **PASS**: the walk
   law (`StableTrees.walkLaw`), centering $b_n$ of `eq:defanbn`, weak convergence against all
   bounded continuous functions, probability limit with Laplace transform
   $e^{\lambda\log\lambda+(\gamma-1)\lambda}$ (printed centering; finding R13) resp. $e^{\lambda\log\lambda}$
   (centering $b_n+(\gamma-1)a_n$); proof by tightness, subsequential Laplace limits and Laplace
   uniqueness. A corrected variant of `eq:cvCauchy`, labelled as such.
2. `Cauchy.example3_*` — **PASS-with-notes**: corrected ℓ⋆, V equivalents, refutations of the
   printed ones (R7), product at line 969, height scale with explicit quantifiers, existence for
   all $\beta\in(0,1)$. The printed polynomial expansion of $h_n$ stays open (false by an unbounded factor).
Provers: GPT 6.1 Sol (both items).
