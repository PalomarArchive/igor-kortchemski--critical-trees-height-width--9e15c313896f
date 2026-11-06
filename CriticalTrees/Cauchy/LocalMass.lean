module

public import CriticalTrees.Cauchy.SurvivalDefinitions
public import CriticalTrees.StableTrees.Defs
public import CriticalTrees.Probability.SlowVariationNonzero
import Mathlib.Tactic

/-! # Non-unarity from the explicit local-Cauchy mass formula

This weak consequence uses only ratio slow variation. It neither defines the
full local-Cauchy interface nor asserts a real-witness/floor-sequence equivalence.
-/

@[expose] public section

open Filter

namespace CriticalTrees.Cauchy

theorem nonunary_of_local_mass (μ : PMF ℕ) (L : ℝ → ℝ)
    (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ n : ℕ, 1 ≤ n → (μ n).toReal = L n / (n : ℝ)^2) : μ 1 ≠ 1 := by
  have hself : Tendsto (fun x => L x / L x) atTop (nhds 1) := by
    simpa only [one_mul] using hL 1 zero_lt_one
  have hevent := Probability.eventually_ne_zero_nat_of_self_div_tendsto hself
  obtain ⟨n, hLn, hn⟩ := (hevent.and (eventually_ge_atTop 2)).exists
  intro h1
  have hzero : μ n = 0 := (μ.apply_eq_zero_iff n).mpr (by
    rw [(μ.apply_eq_one_iff 1).mp h1]
    simp only [Set.mem_singleton_iff]
    omega)
  have hden : (n : ℝ)^2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (show n ≠ 0 by omega))
  have hquot : L n / (n : ℝ)^2 = 0 := by
    rw [← hmass n (by omega), hzero, ENNReal.toReal_zero]
  exact hLn ((div_eq_zero_iff).mp hquot |>.resolve_right hden)

end CriticalTrees.Cauchy
