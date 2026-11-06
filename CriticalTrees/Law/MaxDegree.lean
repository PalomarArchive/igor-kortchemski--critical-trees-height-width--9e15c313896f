module

public import CriticalTrees.Law.DegreeMultiset
public import CriticalTrees.Tree.DegreeBound

/-!
# The maximal degree event under the conditioned tree law
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace CriticalTrees.Law

/-- The maximal-degree event for a size-conditioned tree is the bounded
coordinate event under the iid offspring law conditioned on the bridge event. -/
theorem sizeLaw_maxDegree_le (μ : PMF ℕ) (n N : ℕ) :
    sizeLaw μ n {t : PlaneTree | t.maxDegree ≤ N} =
      ProbabilityTheory.cond (Measure.pi fun _ : Fin n => μ.toMeasure)
        (countBridges n) {ω : Fin n → ℕ | ∀ i, ω i ≤ N} := by
  classical
  let A : Set (Multiset ℕ) := {m | ∀ d ∈ m, d ≤ N}
  have htree : {t : PlaneTree | t.maxDegree ≤ N} =
      {t : PlaneTree | (t.degrees : Multiset ℕ) ∈ A} := by
    ext t
    simp [A, PlaneTree.maxDegree_le_iff_forall_mem_degrees]
  rw [htree, degree_multiset_law μ n A]
  congr 1
  ext ω
  change (∀ d ∈ (List.ofFn ω : Multiset ℕ), d ≤ N) ↔ ∀ i, ω i ≤ N
  simp

end CriticalTrees.Law
