module

public import CriticalTrees.Cauchy.SurvivalDefinitions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.NormNum

/-! # The actual residual integral and a totalized inverse

Source `V_star` is used on `(0,1]`. The inverse is selected on this same
domain; its inverse identities require proofs of range and injectivity.
No such identities are assumed by these definitions.
-/

@[expose] public section

namespace CriticalTrees.Cauchy

noncomputable def survivalScale (μ : PMF ℕ) (s : ℝ) : ℝ :=
  ∫ x in s..1, 1 / (x * ell μ x)

noncomputable def inverseSurvivalScale (μ : PMF ℕ) (y : ℝ) : ℝ := by
  letI : Nonempty (Set.Ioc (0 : ℝ) 1) := ⟨⟨1, by constructor <;> norm_num⟩⟩
  exact (Function.invFun (fun s : Set.Ioc (0 : ℝ) 1 => survivalScale μ s) y).val

end CriticalTrees.Cauchy
