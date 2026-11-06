module

public import CriticalTrees.Optimality.UnaryPerturbation
public import CriticalTrees.Probability.FiniteExponentialCalculus
public import CriticalTrees.Probability.FiniteExponentialProduct

/-! # Actual exponential tilts of the unary-perturbation integer law -/

@[expose] public section

open MeasureTheory CriticalTrees.Probability
open scoped BigOperators NNReal

namespace CriticalTrees.Optimality

noncomputable def unaryTiltLaw {K : ℕ} (ν : Fin (K + 1) → ℝ≥0)
    (h0 : 0 < ν 0) (c : ℝ≥0) (θ : ℝ) : PMF ℤ :=
  (finiteExponentialLaw (unaryWeights ν c) (unaryWeights_sum_ne_zero ν h0 c)
    (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) θ).map (fun i => (i.val : ℤ) - 1)

theorem unaryTiltLaw_atom {K : ℕ} (ν : Fin (K + 1) → ℝ≥0)
    (h0 : 0 < ν 0) (c : ℝ≥0) (θ : ℝ) (j : Fin (K + 1)) :
    (unaryTiltLaw ν h0 c θ ((j.val : ℤ) - 1)).toReal =
      (unaryWeights ν c j : ℝ) * Real.exp (θ * (((j.val : ℤ) - 1 : ℤ) : ℝ)) /
        finiteExpPartition (unaryWeights ν c)
          (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) θ := by
  have hinj : Function.Injective (fun i : Fin (K + 1) => (i.val : ℤ) - 1) := by
    intro i j hij
    apply Fin.ext
    change (i.val : ℤ) - 1 = (j.val : ℤ) - 1 at hij
    omega
  rw [unaryTiltLaw, PMF.map_apply, tsum_fintype, Finset.sum_eq_single j]
  · simpa using finiteExponentialLaw_atom (unaryWeights ν c)
      (unaryWeights_sum_ne_zero ν h0 c) (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) θ j
  · intro i _ hij
    rw [ite_eq_right]
    intro heq
    exact hij (hinj heq.symm)
  · simp

theorem integral_unaryTiltLaw {K : ℕ} (ν : Fin (K + 1) → ℝ≥0)
    (h0 : 0 < ν 0) (c : ℝ≥0) (θ : ℝ) (f : ℤ → ℝ) :
    (∫ z, f z ∂(unaryTiltLaw ν h0 c θ).toMeasure) =
      ∫ i, f ((i.val : ℤ) - 1) ∂(finiteExponentialLaw (unaryWeights ν c)
        (unaryWeights_sum_ne_zero ν h0 c)
        (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) θ).toMeasure := by
  rw [unaryTiltLaw, ← PMF.toMeasure_map _ _ (measurable_of_countable _),
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]

theorem integrable_unaryTiltLaw {K : ℕ} (ν : Fin (K + 1) → ℝ≥0)
    (h0 : 0 < ν 0) (c : ℝ≥0) (θ : ℝ) (f : ℤ → ℝ) :
    Integrable f (unaryTiltLaw ν h0 c θ).toMeasure := by
  rw [unaryTiltLaw, ← PMF.toMeasure_map _ _ (measurable_of_countable _)]
  exact (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable).mpr Integrable.of_finite

theorem unaryTiltLaw_mean {K : ℕ} (ν : Fin (K + 1) → ℝ≥0)
    (h0 : 0 < ν 0) (c : ℝ≥0) (θ : ℝ) :
    (∫ z : ℤ, (z : ℝ) ∂(unaryTiltLaw ν h0 c θ).toMeasure) =
      finiteExpMean (unaryWeights ν c) (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) θ := by
  rw [integral_unaryTiltLaw, integral_finiteExponentialLaw_eq_mean]

theorem unaryTiltLaw_abs_moment_le {K : ℕ} (ν : Fin (K + 1) → ℝ≥0)
    (h0 : 0 < ν 0) (c : ℝ≥0) (θ : ℝ) (j : ℕ) :
    (∫ z : ℤ, |(z : ℝ)| ^ j ∂(unaryTiltLaw ν h0 c θ).toMeasure) ≤
      ((K : ℝ) + 1) ^ j := by
  rw [integral_unaryTiltLaw]
  calc
    _ ≤ ∫ _ : Fin (K + 1), ((K : ℝ) + 1) ^ j
        ∂(finiteExponentialLaw (unaryWeights ν c) (unaryWeights_sum_ne_zero ν h0 c)
          (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) θ).toMeasure := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro i
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [abs_le]
      have hi : (i.val : ℝ) ≤ K := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val, Nat.cast_nonneg (α := ℝ) K]
    _ = _ := by simp

/-- The normalizing factor and exponential factor for the genuine integer sum event. -/
theorem unaryTiltLaw_change_sum {K : ℕ} (ν : Fin (K + 1) → ℝ≥0)
    (h0 : 0 < ν 0) (c : ℝ≥0) (θ : ℝ) (n : ℕ) (k : ℤ) :
    (Measure.pi (fun _ : Fin n => (unaryPerturbationLaw ν h0 c).toMeasure)).real
        {ω | ∑ i, ω i = k} =
      (finiteExpPartition (unaryWeights ν c) (fun i => (((i.val : ℤ) - 1 : ℤ) : ℝ)) θ /
        ∑ j, (unaryWeights ν c j : ℝ)) ^ n * Real.exp (-θ * k) *
      (Measure.pi (fun _ : Fin n => (unaryTiltLaw ν h0 c θ).toMeasure)).real
        {ω | ∑ i, ω i = k} :=
  finiteExponentialLaw_change_integer_sum (unaryWeights ν c)
    (unaryWeights_sum_ne_zero ν h0 c) (fun i => (i.val : ℤ) - 1) θ n k

end CriticalTrees.Optimality
