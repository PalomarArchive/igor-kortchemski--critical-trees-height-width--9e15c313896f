module

public import CriticalTrees.Optimality.SparseResidual

/-! # The empty gaps between consecutive sparse support atoms -/

@[expose] public section

open scoped ENNReal NNReal BigOperators

namespace CriticalTrees.Optimality.SparseChain

theorem offspringLaw_apply_lt_next (C : SparseChain) (k x : ℕ)
    (hx : x < (C.stage (k + 1)).cutoff) :
    C.offspringLaw x = ((C.stage k).weights x : ℝ≥0∞) +
      if x = 1 then C.residual else 0 := by
  classical
  rw [C.offspringLaw_apply, C.weights_apply_eq_sum]
  congr 1
  apply tsum_eq_sum
  intro i hi
  have hki : k + 3 ≤ i := by
    have : ¬ i < k + 3 := by simpa only [Finset.mem_range] using hi
    omega
  have hs := C.support_strictMono.monotone hki
  change (C.stage (k + 1)).cutoff ≤ C.support i at hs
  have hne : x ≠ C.support i := by omega
  simp [hne]

theorem offspringLaw_next_toReal (C : SparseChain) (k : ℕ) :
    (C.offspringLaw (C.stage (k + 1)).cutoff).toReal =
      (C.stage k).delta / (2 * (((C.stage (k + 1)).cutoff : ℝ) - 1)) := by
  have h := C.offspringLaw_support_atom (k + 3) (by omega)
  change C.offspringLaw (C.stage (k + 1)).cutoff = ENNReal.ofReal (C.mass (k + 3)) at h
  rw [h, ENNReal.toReal_ofReal (C.mass_nonneg _)]
  rfl

theorem restriction_support_witness (C : SparseChain) (k : ℕ) :
    ∃ j ∈ {j : ℕ | j ≤ (C.stage (k + 1)).cutoff - 1}, j ∈ C.offspringLaw.support := by
  refine ⟨0, Nat.zero_le _, ?_⟩
  rw [PMF.mem_support_iff, C.offspringLaw_zero]
  norm_num

end CriticalTrees.Optimality.SparseChain
