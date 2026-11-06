module

public import CriticalTrees.Optimality.SparseChain
public import CriticalTrees.Law.UnaryCompletion

/-! # The genuine critical offspring law of a sparse chain -/

@[expose] public section

open scoped ENNReal BigOperators

namespace CriticalTrees.Optimality.SparseChain

noncomputable def offspringLaw (C : SparseChain) : PMF ℕ :=
  (Law.unaryCompletion (fun i => ENNReal.ofReal (C.mass i)) C.mass_moment_limits.2).map
    C.support

theorem offspringLaw_critical (C : SparseChain) : Law.IsCritical C.offspringLaw :=
  Law.unaryCompletion_map_critical _ _ C.support rfl C.mass_moment_limits.1

theorem offspringLaw_support_atom (C : SparseChain) (i : ℕ) (hi : i ≠ 1) :
    C.offspringLaw (C.support i) = ENNReal.ofReal (C.mass i) := by
  rw [offspringLaw, Probability.pmf_map_apply_injective _ _ C.support_strictMono.injective]
  exact Law.unaryCompletion_apply_of_ne_one _ _ i hi

theorem offspringLaw_zero (C : SparseChain) : C.offspringLaw 0 = 1 / 2 := by
  have h := C.offspringLaw_support_atom 0 (by omega)
  norm_num [support, mass, ENNReal.ofReal_div_of_pos] at h
  simpa only [one_div] using h

theorem offspringLaw_one_pos (C : SparseChain) : 0 < C.offspringLaw 1 := by
  have hmap : C.offspringLaw 1 =
      Law.unaryCompletion (fun i => ENNReal.ofReal (C.mass i)) C.mass_moment_limits.2 1 :=
    Probability.pmf_map_apply_injective _ _ C.support_strictMono.injective 1
  rw [hmap]
  have hle := Law.unaryCompletion_le (fun i => ENNReal.ofReal (C.mass i))
    C.mass_moment_limits.2 1
  have hpos : 0 < ENNReal.ofReal (C.mass 1) := by norm_num [mass]
  exact hpos.trans_le hle

theorem offspringLaw_admissible (C : SparseChain) (n : ℕ) (hn : 0 < n) :
    Law.Admissible C.offspringLaw n := by
  have h0 : C.offspringLaw 0 ≠ 0 := by rw [C.offspringLaw_zero]; norm_num
  have h := Law.admissible_comb C.offspringLaw 1 (n - 1) (by omega) h0
    (ne_of_gt C.offspringLaw_one_pos)
  simpa [show 1 + (n - 1) = n by omega] using h

end CriticalTrees.Optimality.SparseChain
