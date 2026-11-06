module

public import CriticalTrees.Probability.CharacteristicGap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! # A characteristic-function gap obtained by retaining one atom

Only one ordering of the independent pair is retained. This accounts for
one half of the usual two-ordering symmetrization lower bound.
-/

@[expose] public section

open MeasureTheory Complex Set

namespace CriticalTrees.Probability

/-- Symmetrization for a unit-modulus function on a countable probability space. -/
theorem integral_one_sub_re_mul_conj {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (p : PMF α)
    (f : α → ℂ) (hf : ∀ x, ‖f x‖ = 1) :
    (∫ y, ∫ x, 1 - (f x * (starRingEnd ℂ) (f y)).re ∂p.toMeasure ∂p.toMeasure) =
      1 - ‖∫ x, f x ∂p.toMeasure‖ ^ 2 := by
  have hi : Integrable f p.toMeasure := Integrable.of_bound
    (measurable_of_countable _).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => (hf x).le)
  have hinner : ∀ y, (∫ x, 1 - (f x * (starRingEnd ℂ) (f y)).re ∂p.toMeasure) =
      1 - ((∫ x, f x ∂p.toMeasure) * (starRingEnd ℂ) (f y)).re := by
    intro y
    have hre : (∫ x, (f x * (starRingEnd ℂ) (f y)).re ∂p.toMeasure) =
        (∫ x, f x * (starRingEnd ℂ) (f y) ∂p.toMeasure).re :=
      integral_re (hi.mul_const _)
    rw [integral_sub (f := fun _ => (1 : ℝ))
      (g := fun x => (f x * (starRingEnd ℂ) (f y)).re)
      (integrable_const 1) (hi.mul_const _).re, hre, integral_mul_const]
    simp
  simp_rw [hinner]
  have hci : Integrable (fun x => (starRingEnd ℂ) (f x)) p.toMeasure :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by simp [hf x])
  have hre : (∫ y, ((∫ x, f x ∂p.toMeasure) * (starRingEnd ℂ) (f y)).re
      ∂p.toMeasure) =
      (∫ y, (∫ x, f x ∂p.toMeasure) * (starRingEnd ℂ) (f y) ∂p.toMeasure).re :=
    integral_re (hci.const_mul _)
  rw [integral_sub (f := fun _ => (1 : ℝ))
    (g := fun y => ((∫ x, f x ∂p.toMeasure) * (starRingEnd ℂ) (f y)).re)
    (integrable_const 1) (hci.const_mul _).re, hre, integral_const_mul, integral_conj]
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]

/-- Restrict one member of the symmetrization pair to a fixed atom and the
other to a measurable set. No assumption on the atom's mass is needed. -/
theorem norm_integral_sq_gap_ge_atom {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (p : PMF α)
    (f : α → ℂ) (hf : ∀ x, ‖f x‖ = 1) (a : α) (s : Set α)
    (hs : MeasurableSet s) {d : ℝ}
    (hgap : ∀ x ∈ s, d ≤ 1 - (f x * (starRingEnd ℂ) (f a)).re) :
    (p a).toReal * d * (p.toMeasure s).toReal ≤
      1 - ‖∫ x, f x ∂p.toMeasure‖ ^ 2 := by
  let g : α → α → ℝ := fun y x => 1 - (f x * (starRingEnd ℂ) (f y)).re
  have hg0 : ∀ y x, 0 ≤ g y x := by
    intro y x
    have h := Complex.re_le_norm (f x * (starRingEnd ℂ) (f y))
    rw [norm_mul, Complex.norm_conj, hf x, hf y, one_mul] at h
    dsimp [g]
    linarith
  have hgi : ∀ y, Integrable (g y) p.toMeasure := by
    intro y
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 2
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 y x)]
    have h := Complex.abs_re_le_norm (f x * (starRingEnd ℂ) (f y))
    rw [norm_mul, Complex.norm_conj, hf x, hf y, one_mul] at h
    dsimp [g]
    linarith [(abs_le.mp h).1]
  have houter : Integrable (fun y => ∫ x, g y x ∂p.toMeasure) p.toMeasure := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 2
    apply Filter.Eventually.of_forall
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (hg0 y))]
    calc
      _ ≤ ∫ _ : α, (2 : ℝ) ∂p.toMeasure := integral_mono (hgi y) (integrable_const 2)
        (fun x => by
          have h := Complex.abs_re_le_norm (f x * (starRingEnd ℂ) (f y))
          rw [norm_mul, Complex.norm_conj, hf x, hf y, one_mul] at h
          dsimp [g]; linarith [(abs_le.mp h).1])
      _ = 2 := by simp
  have hset : d * (p.toMeasure s).toReal ≤ ∫ x, g a x ∂p.toMeasure := by
    calc
      _ = ∫ _ in s, d ∂p.toMeasure := by simp [measureReal_def, mul_comm]
      _ ≤ ∫ x in s, g a x ∂p.toMeasure := setIntegral_mono_on
        (integrable_const d) (hgi a).integrableOn hs hgap
      _ ≤ _ := setIntegral_le_integral (hgi a) (Filter.Eventually.of_forall (hg0 a))
  calc
    _ ≤ (p a).toReal * (∫ x, g a x ∂p.toMeasure) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hset ENNReal.toReal_nonneg
    _ = ∫ y in {a}, (∫ x, g y x ∂p.toMeasure) ∂p.toMeasure := by
      rw [integral_singleton, measureReal_def, p.toMeasure_apply_singleton a (measurableSet_singleton a)]
      rfl
    _ ≤ ∫ y, ∫ x, g y x ∂p.toMeasure ∂p.toMeasure :=
      setIntegral_le_integral houter (Filter.Eventually.of_forall
        (fun y => integral_nonneg (hg0 y)))
    _ = _ := integral_one_sub_re_mul_conj p f hf

end CriticalTrees.Probability
