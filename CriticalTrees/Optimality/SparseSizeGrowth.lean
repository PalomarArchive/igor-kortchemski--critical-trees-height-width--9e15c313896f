module

public import CriticalTrees.Optimality.SparseConstruction

/-! # Strict growth of the selected conditioned tree sizes -/

@[expose] public section

namespace CriticalTrees.Optimality

theorem sparseTreeSize_strictMono (C : SparseChain) : StrictMono (sparseTreeSize C) := by
  apply strictMono_nat_of_lt_succ
  intro k
  let δ := (C.stage k).delta
  let A := (C.stage (k + 1)).cutoff
  let B := (C.stage (k + 1 + 1)).cutoff
  have hδ : 0 < δ := (C.stage k).delta_pos
  have hδone : δ < 1 := (C.stage k).delta_lt_one
  have hA : 2 ≤ A := (C.stage (k + 1)).cutoff_ge_two
  have hB : 2 ≤ B := (C.stage (k + 1 + 1)).cutoff_ge_two
  have hAB : A < B := C.growth (k + 1)
  have hhalf : (C.stage (k + 1)).delta = δ / 2 := by
    rw [C.step k, SparsePrefix.extend_delta]
  have hupper := (sparseCeil_bounds hδ hδone (show 0 < A by omega)).2.2
  have hlower := (sparseCeil_bounds (C.stage (k + 1)).delta_pos
    (C.stage (k + 1)).delta_lt_one (show 0 < B by omega)).2.1
  change δ * (sparseTreeSize C k : ℝ) < (A : ℝ) + δ at hupper
  change (B : ℝ) ≤ (C.stage (k + 1)).delta * (sparseTreeSize C (k + 1) : ℝ) at hlower
  rw [hhalf] at hlower
  have hAR : (2 : ℝ) ≤ A := by exact_mod_cast hA
  have hABR : (A : ℝ) < B := by exact_mod_cast hAB
  have hm : (sparseTreeSize C k : ℝ) < (sparseTreeSize C (k + 1) : ℝ) := by
    nlinarith
  exact_mod_cast hm

end CriticalTrees.Optimality
