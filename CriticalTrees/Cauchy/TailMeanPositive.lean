module

public import CriticalTrees.Cauchy.TailMeanBasics
public import CriticalTrees.Cauchy.LocalCauchy
import Mathlib.Tactic

/-! # Positivity of every actual local-Cauchy upper-tail first moment -/

@[expose] public section

open Filter
open scoped ENNReal

namespace CriticalTrees.Cauchy

/-- Infinite eventual offspring support and genuine integrability give a
strictly positive contribution beyond every real threshold. -/
theorem IsLocalCauchy.tailFirstMoment_pos {μ : PMF ℕ} (hμ : IsLocalCauchy μ) (x : ℝ) :
    0 < tailFirstMoment μ x := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hμ.eventually_support
  let k : ℕ := max N (max (Nat.ceil x) 1)
  have hkN : N ≤ k := le_max_left _ _
  have hkceil : Nat.ceil x ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hk1 : 1 ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  have hkx : x ≤ (k : ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast hkceil)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hatom : 0 < (μ k).toReal := ENNReal.toReal_pos (hN k hkN) (μ.apply_ne_top k)
  exact (mul_pos hkpos hatom).trans_le
    (natCast_mul_atom_le_tailFirstMoment μ hμ.1 x k hkx)

end CriticalTrees.Cauchy
