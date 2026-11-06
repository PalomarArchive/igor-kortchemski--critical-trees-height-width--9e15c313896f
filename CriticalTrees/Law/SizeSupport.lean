module

public import CriticalTrees.Law.DegreeMultiset

/-!
# Support of the genuine size-conditioned finite-tree law

The law is supported on the exact size fiber. Event comparisons therefore need
only hold on that fiber. The canonical inadmissible law is zero, so all results
also include null conditioning and size zero without choosing a default tree.
No global instance is added for the size-indexed probability/zero dichotomy.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CriticalTrees.Law

/-- Intersecting with the exact size fiber does not change event probability. -/
theorem sizeLaw_apply_inter_size (μ : PMF ℕ) (n : ℕ) (A : Set PlaneTree) :
    sizeLaw μ n A = sizeLaw μ n ({t : PlaneTree | t.size = n} ∩ A) := by
  classical
  rw [sizeLaw_apply_eq_tsum_size, sizeLaw_apply_eq_tsum_size]
  apply tsum_congr
  intro t
  simp [Set.indicator]

/-- Every size-conditioned law gives zero mass to the complement of its size fiber. -/
theorem sizeLaw_compl_size (μ : PMF ℕ) (n : ℕ) :
    sizeLaw μ n {t : PlaneTree | t.size = n}ᶜ = 0 := by
  rw [sizeLaw_apply_inter_size, Set.inter_compl_self, measure_empty]

/-- The source size identity holds almost surely, including under the zero law. -/
theorem ae_size_eq (μ : PMF ℕ) (n : ℕ) :
    ∀ᵐ t ∂sizeLaw μ n, t.size = n := by
  apply ae_iff.mpr
  exact sizeLaw_compl_size μ n

/-- Restriction to the exact size fiber leaves the law unchanged. -/
theorem restrict_sizeLaw_size (μ : PMF ℕ) (n : ℕ) :
    (sizeLaw μ n).restrict {t : PlaneTree | t.size = n} = sizeLaw μ n := by
  ext A hA
  rw [Measure.restrict_apply hA, Set.inter_comm, ← sizeLaw_apply_inter_size]

/-- On every size, the normalized law is either zero or a probability measure.
This is a theorem rather than a global instance. -/
theorem isZeroOrProbabilityMeasure_sizeLaw (μ : PMF ℕ) (n : ℕ) :
    IsZeroOrProbabilityMeasure (sizeLaw μ n) := by
  by_cases hzero : sizeMass μ n = 0
  · rw [sizeLaw_eq_zero hzero]
    infer_instance
  · let := isProbabilityMeasure_sizeLaw μ (n := n) (pos_iff_ne_zero.mpr hzero)
    infer_instance

/-- Uniform subprobability bound, without an admissibility premise. -/
theorem sizeLaw_apply_le_one (μ : PMF ℕ) (n : ℕ) (A : Set PlaneTree) :
    sizeLaw μ n A ≤ 1 := by
  let := isZeroOrProbabilityMeasure_sizeLaw μ n
  exact prob_le_one

theorem sizeLaw_apply_ne_top (μ : PMF ℕ) (n : ℕ) (A : Set PlaneTree) :
    sizeLaw μ n A ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (sizeLaw_apply_le_one μ n A)

/-- The real-valued event probability is also bounded by one at all sizes. -/
theorem sizeLaw_real_le_one (μ : PMF ℕ) (n : ℕ) (A : Set PlaneTree) :
    (sizeLaw μ n).real A ≤ 1 := by
  let := isZeroOrProbabilityMeasure_sizeLaw μ n
  exact measureReal_le_one

/-- Event containment only needs to hold on trees of the conditioned size. -/
theorem sizeLaw_mono_on_size (μ : PMF ℕ) (n : ℕ) (A B : Set PlaneTree)
    (hAB : ∀ t : PlaneTree, t.size = n → t ∈ A → t ∈ B) :
    sizeLaw μ n A ≤ sizeLaw μ n B := by
  rw [sizeLaw_apply_inter_size μ n A, sizeLaw_apply_inter_size μ n B]
  apply measure_mono
  rintro t ⟨ht, hA⟩
  exact ⟨ht, hAB t ht hA⟩

/-- Real-valued event monotonicity on the exact size fiber. -/
theorem sizeLaw_real_mono_on_size (μ : PMF ℕ) (n : ℕ) (A B : Set PlaneTree)
    (hAB : ∀ t : PlaneTree, t.size = n → t ∈ A → t ∈ B) :
    (sizeLaw μ n).real A ≤ (sizeLaw μ n).real B := by
  change (sizeLaw μ n A).toReal ≤ (sizeLaw μ n B).toReal
  exact ENNReal.toReal_mono (sizeLaw_apply_ne_top μ n B)
    (sizeLaw_mono_on_size μ n A B hAB)

end CriticalTrees.Law
