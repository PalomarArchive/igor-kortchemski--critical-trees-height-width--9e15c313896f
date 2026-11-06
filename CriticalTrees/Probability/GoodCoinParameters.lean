module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Choosing the prefix fraction after a degree cutoff -/

@[expose] public section

namespace CriticalTrees.Probability

/-- Any head probability strictly below one can be accommodated by first
choosing the high-degree mass allowance, then the prefix fraction after K. -/
theorem exists_good_coin_parameters {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ β : ℝ, β ∈ Set.Ioo 0 1 ∧ ∀ K : ℕ,
      ∃ δ : ℝ, δ ∈ Set.Ioo 0 1 ∧
        q ≤ 1 - β / (1 - δ) - δ * K / (1 - δ) := by
  refine ⟨(1-q)/4, ⟨by linarith, by linarith⟩, ?_⟩
  intro K
  let δ : ℝ := min (1/4) ((1-q)/(4*((K:ℝ)+1)))
  have hk : 0 < (K:ℝ)+1 := by positivity
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hδquarter : δ ≤ 1/4 := min_le_left _ _
  have hδbound : δ * (4*((K:ℝ)+1)) ≤ 1-q :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨δ, ⟨hδ, by linarith⟩, ?_⟩
  have hden : 0 < 1-δ := by linarith
  have hβ : (1-q)/4 ≤ ((1-q)/2)*(1-δ) := by nlinarith
  have hKδ : δ * (K:ℝ) ≤ ((1-q)/2)*(1-δ) := by nlinarith
  have hfirst := (div_le_iff₀ hden).mpr hβ
  have hsecond := (div_le_iff₀ hden).mpr hKδ
  linarith

/-- Construct an actual coin PMF with a specified real head probability. -/
theorem exists_coin_of_head_probability {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∃ coin : PMF Bool, (coin true).toReal = q := by
  let f : Bool → ENNReal := fun b => if b = true then ENNReal.ofReal q else ENNReal.ofReal (1-q)
  have hf : ∑ b : Bool, f b = 1 := by
    simp only [Fintype.sum_bool, f, Bool.false_eq_true, ite_false, ite_true]
    rw [← ENNReal.ofReal_add hq0 (by linarith)]
    simp
  refine ⟨PMF.ofFintype f hf, ?_⟩
  simp [PMF.ofFintype_apply, f, ENNReal.toReal_ofReal hq0]

end CriticalTrees.Probability
