module

public import CriticalTrees.Optimality.UnaryTiltExistence
public import CriticalTrees.Probability.FiniteExponentialAtoms

/-! # Uniform lattice-LLT hypotheses for the actual tilted family -/

@[expose] public section

open MeasureTheory CriticalTrees.Probability
open scoped BigOperators NNReal

namespace CriticalTrees.Optimality

theorem unaryTiltLaw_atom_lower {K : ℕ} (hK : 1 ≤ K)
    (ν : Fin (K + 1) → ℝ≥0) (h0 : 0 < ν 0) (c : ℝ≥0) (ε L θ : ℝ)
    (hmass : ∑ i, (ν i : ℝ) = 1 - ε) (hc : (c : ℝ) ≤ ε)
    (hθ : 0 ≤ θ) (hθL : θ ≤ L) (j : Fin (K + 1)) :
    (ν j : ℝ) * Real.exp (-2 * (((K : ℝ) + 1) * L)) ≤
      (unaryTiltLaw ν h0 c θ ((j.val : ℤ) - 1)).toReal := by
  have hm : (∑ i, (unaryWeights ν c i : ℝ)) ≤ 1 := by
    rw [unaryWeights_real_sum hK, hmass]
    linarith
  have hwj : (ν j : ℝ) ≤ (unaryWeights ν c j : ℝ) := by
    dsimp [unaryWeights]
    exact_mod_cast (le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ if j.val = 1 then c else 0 from zero_le))
  have h := finiteExponentialLaw_atom_lower (unaryWeights ν c)
    (unaryWeights_sum_ne_zero ν h0 c) (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ))
    ((K : ℝ) + 1) L θ (by positivity) unaryStep_abs_le hθ hθL hm j (ν j)
    (ν j).coe_nonneg hwj
  rw [unaryTiltLaw_atom]
  simpa only [finiteExponentialLaw_atom] using h

theorem exists_unaryTilt_uniform_adjacent_atoms {K : ℕ}
    (ν : Fin (K + 1) → ℝ≥0) (h0 : 0 < ν 0)
    (h1 : ∃ j, j.val = 1 ∧ 0 < ν j) (ε L : ℝ)
    (hmass : ∑ i, (ν i : ℝ) = 1 - ε) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 / 2 ∧ ∀ c : ℝ≥0, (c : ℝ) ≤ ε →
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ L →
        γ < (unaryTiltLaw ν h0 c θ (-1)).toReal ∧
        γ < (unaryTiltLaw ν h0 c θ 0).toReal := by
  obtain ⟨j, hj, hjpos⟩ := h1
  have hK : 1 ≤ K := by have := j.isLt; omega
  let B : ℝ := min (ν 0 : ℝ) (ν j : ℝ) * Real.exp (-2 * (((K : ℝ) + 1) * L))
  have hν0 : (0 : ℝ) < ν 0 := by exact_mod_cast h0
  have hνj : (0 : ℝ) < ν j := by exact_mod_cast hjpos
  have hB : 0 < B := mul_pos (lt_min hν0 hνj) (Real.exp_pos _)
  refine ⟨min (1 / 4) (B / 2), lt_min (by norm_num) (by positivity),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  intro c hc θ hθ hθL
  have hγB : min (1 / 4) (B / 2) < B :=
    (min_le_right _ _).trans_lt (by linarith)
  have hminus := unaryTiltLaw_atom_lower hK ν h0 c ε L θ hmass hc hθ hθL 0
  have hzero := unaryTiltLaw_atom_lower hK ν h0 c ε L θ hmass hc hθ hθL j
  simp only [Fin.val_zero, Nat.cast_zero, zero_sub] at hminus
  simp only [hj, Nat.cast_one, sub_self] at hzero
  constructor
  · exact hγB.trans_le ((mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.exp_pos _).le).trans hminus)
  · exact hγB.trans_le ((mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Real.exp_pos _).le).trans hzero)

theorem unaryTiltLaw_second_moment_lt {K : ℕ} (ν : Fin (K + 1) → ℝ≥0)
    (h0 : 0 < ν 0) (c : ℝ≥0) (θ : ℝ) :
    (∫ z : ℤ, (z : ℝ) ^ 2 ∂(unaryTiltLaw ν h0 c θ).toMeasure) <
      ((K : ℝ) + 1) ^ 2 + 1 := by
  have h := unaryTiltLaw_abs_moment_le ν h0 c θ 2
  simp only [sq_abs] at h
  linarith

theorem unaryTiltLaw_third_moment_lt {K : ℕ} (ν : Fin (K + 1) → ℝ≥0)
    (h0 : 0 < ν 0) (c : ℝ≥0) (θ : ℝ) :
    (∫ z : ℤ, |(z : ℝ)| ^ 3 ∂(unaryTiltLaw ν h0 c θ).toMeasure) <
      ((K : ℝ) + 1) ^ 3 + 1 := by
  have h := unaryTiltLaw_abs_moment_le ν h0 c θ 3
  linarith

end CriticalTrees.Optimality
