module

public import CriticalTrees.Cauchy.ScalarLimitProof

/-! # Scalar Cauchy convergence

`cauchy_scalar_limit` proves the limit with the printed truncated centering
and Laplace exponent `lam * log lam + (gamma - 1) * lam` (finding R13).
`cauchy_scalar_limit_correctedCentering` proves the source's intended
Laplace exponent `lam * log lam`, using the corrected centering.

The proofs use tightness, direct Laplace convergence, Prokhorov compactness,
second-moment truncation, and uniqueness of finite Laplace transforms.
-/
