module

public import CriticalTrees.Optimality.UnaryTiltEstimates
public import CriticalTrees.Probability.FiniteExponentialExistence

/-! # A uniformly bounded prescribed-mean tilt for the actual finite family -/

@[expose] public section

open MeasureTheory CriticalTrees.Probability
open scoped BigOperators NNReal

namespace CriticalTrees.Optimality

theorem exists_unaryTilt_prescribed_mean {K : ℕ}
    (ν : Fin (K + 1) → ℝ≥0) (h0 : 0 < ν 0)
    (hhigher : ∃ j, 2 ≤ j.val ∧ 0 < ν j) (ε δ : ℝ) (hδ : 0 ≤ δ)
    (hmass : ∑ i, (ν i : ℝ) = 1 - ε)
    (hmean : (∑ i, (i.val : ℝ) * (ν i : ℝ)) + ε = 1 - δ) :
    ∃ L : ℝ, 0 < L ∧ ∀ c : ℝ≥0, (c : ℝ) ≤ ε → ∀ s : ℝ, 0 ≤ s → s ≤ δ →
      ∃ θ ∈ Set.Icc 0 L,
        (∫ z : ℤ, (z : ℝ) ∂(unaryTiltLaw ν h0 c θ).toMeasure) = -δ + s := by
  obtain ⟨j, hj, hjpos⟩ := hhigher
  have ha : (0 : ℝ) < ν j := by exact_mod_cast hjpos
  have hK : 1 ≤ K := by have := j.isLt; omega
  refine ⟨1 / (ν j : ℝ) + 1, by positivity, ?_⟩
  intro c hc s hs hsδ
  have hw := unaryWeights_sum_ne_zero ν h0 c
  have hm : (∑ i, (unaryWeights ν c i : ℝ)) ≤ 1 := by
    rw [unaryWeights_real_sum hK, hmass]
    linarith
  have hx (i : Fin (K + 1)) : -1 ≤ (((i.val : ℤ) - 1 : ℤ) : ℝ) := by
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have hxj : 1 ≤ (((j.val : ℤ) - 1 : ℤ) : ℝ) := by
    have hjR : (2 : ℝ) ≤ j.val := by exact_mod_cast hj
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
    linarith
  have hwj : (ν j : ℝ) ≤ (unaryWeights ν c j : ℝ) := by
    dsimp [unaryWeights]
    exact_mod_cast (le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ if j.val = 1 then c else 0 from zero_le))
  have hu := (finiteExpMean_pos_at_uniform_upper (unaryWeights ν c) hw
    (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) hx hm j hxj (ν j) ha hwj).2
  obtain ⟨θ, hθ, htarget⟩ := exists_finiteExpMean_eq (unaryWeights ν c) hw
    (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) (1 / (ν j : ℝ) + 1) (-δ + s)
    (by positivity)
    (by have hz := unaryExpMean_zero_le hK ν h0 c ε δ hδ hc hmass hmean; linarith)
    (by linarith)
  refine ⟨θ, hθ, ?_⟩
  rwa [unaryTiltLaw_mean]

end CriticalTrees.Optimality
