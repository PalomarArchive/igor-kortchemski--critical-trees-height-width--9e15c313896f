module

import CriticalTrees.Optimality.LargeDegree
open MeasureTheory Filter CriticalTrees
open scoped Topology ENNReal NNReal BigOperators
set_option pp.funBinderTypes true
-- Exact independently reviewed O04 targets, now no-hole examples.
example (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
  ∃ μ : PMF ℕ, Law.IsCritical μ ∧
    Filter.limsup (fun n : ℕ =>
      (Law.sizeLaw μ n {t : PlaneTree | (n : ℝ) / f n < (t.maxDegree : ℝ)}).toReal)
      (Law.admissibleAtTop μ) = 1 := Optimality.large_degree_limsup f hf
example (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
  ∃ μ : PMF ℕ, Law.IsCritical μ ∧ μ 0 ≠ 0 ∧ μ 1 ≠ 0 ∧
    ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ i, Law.Admissible μ (n i)) ∧
      Tendsto (fun i : ℕ =>
        (Law.sizeLaw μ (n i)
          {t : PlaneTree | (n i : ℝ) / f (n i) < (t.maxDegree : ℝ)}).toReal)
        atTop (𝓝 1) := Optimality.large_degree_subsequence f hf
open Optimality
example (C : SparseChain) (k : ℕ)
  (hμ : ∃ j ∈ {j : ℕ | j ≤ (C.stage (k + 1)).cutoff - 1}, j ∈ C.offspringLaw.support) :
  (C.offspringLaw.filter {j : ℕ | j ≤ (C.stage (k + 1)).cutoff - 1} hμ).map
    (fun j : ℕ => (j : ℤ) - 1) =
  unaryPerturbationLaw (C.stage k).vector (C.stage k).vector_zero_pos
    (1 - ∑' i, ENNReal.ofReal (C.mass i)).toNNReal := C.restricted_shifted_law k hμ
example (C : SparseChain) (k : ℕ) :
  ((1 - ∑' i, ENNReal.ofReal (C.mass i)).toNNReal : ℝ) ≤ (C.stage k).epsilon :=
  C.residual_le_epsilon k
#check @large_degree_limsup
#check @large_degree_subsequence
#check @sparseChainOf_maxDegree_bound
#check @SparseChain.restricted_shifted_law
#check @SparseChain.residual_le_epsilon
#print Law.IsCritical
#print Law.admissibleAtTop
#print Law.sizeLaw
#print SparseChain.offspringLaw
