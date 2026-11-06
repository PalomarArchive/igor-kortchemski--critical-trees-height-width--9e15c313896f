module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Conditional uniformity on a finite fibre

A finite measure whose singleton masses are equal on a positive-mass finite
set becomes the actual uniform measure on that set after conditioning. The
equal-atom premise is a generic hypothesis: source applications must prove it
from their genuine pushforward law and counting argument.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace CriticalTrees.Probability

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- A finite set with constant atom mass has cardinality times that mass. -/
theorem measure_finset_eq_card_mul (μ : Measure α) (F : Finset α) (c : ℝ≥0∞)
    (hc : ∀ x ∈ F, μ {x} = c) : μ (F : Set α) = (F.card : ℝ≥0∞) * c := by
  classical
  calc
    μ (F : Set α) = ∑ x ∈ F, μ {x} := sum_measure_singleton.symm
    _ = ∑ _x ∈ F, c := Finset.sum_congr rfl hc
    _ = (F.card : ℝ≥0∞) * c := by simp only [Finset.sum_const, nsmul_eq_mul]

/-- Conditioning constant finite atom masses gives a uniform finite-set law.
The nonzero event premise excludes canonical null conditioning. -/
theorem cond_finset_eq_uniformOfFinset_of_constant_atoms [Countable α]
    (μ : Measure α) [IsFiniteMeasure μ] (F : Finset α) (c : ℝ≥0∞)
    (hF : μ (F : Set α) ≠ 0) (hc : ∀ x ∈ F, μ {x} = c) :
    ProbabilityTheory.cond μ (F : Set α) = Measure.uniformOfFinset F := by
  classical
  have hnonempty : F.Nonempty := by
    by_contra h
    have hempty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [hempty, Finset.coe_empty, measure_empty, ne_eq, not_true_eq_false] at hF
  obtain ⟨x, hx⟩ := hnonempty
  have hmass := measure_finset_eq_card_mul μ F c hc
  have hc0 : c ≠ 0 := by
    intro hzero
    apply hF
    rw [hmass, hzero, mul_zero]
  have hctop : c ≠ ⊤ := by
    rw [← hc x hx]
    exact measure_ne_top μ {x}
  apply Measure.ext_of_singleton
  intro a
  rw [ProbabilityTheory.cond_apply F.measurableSet,
    Measure.uniformOfFinset_apply_singleton]
  by_cases ha : a ∈ F
  · rw [ite_eq_left ha, Set.inter_singleton_of_mem ha, hc a ha, hmass,
      ENNReal.mul_inv (Or.inr hctop) (Or.inr hc0), mul_assoc,
      ENNReal.inv_mul_cancel hc0 hctop, mul_one]
  · rw [ite_eq_right ha, Set.inter_singleton_of_notMem ha, measure_empty, mul_zero]

/-- Pairwise equal atom masses on a nonnull finite event imply conditional
uniformity on exactly that event. -/
theorem cond_finset_eq_uniformOfFinset [Countable α]
    (μ : Measure α) [IsFiniteMeasure μ] (F : Finset α)
    (hF : μ (F : Set α) ≠ 0)
    (hequal : ∀ x ∈ F, ∀ y ∈ F, μ {x} = μ {y}) :
    ProbabilityTheory.cond μ (F : Set α) = Measure.uniformOfFinset F := by
  classical
  have hnonempty : F.Nonempty := by
    by_contra h
    have hempty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [hempty, Finset.coe_empty, measure_empty, ne_eq, not_true_eq_false] at hF
  obtain ⟨x, hx⟩ := hnonempty
  apply cond_finset_eq_uniformOfFinset_of_constant_atoms μ F (μ {x}) hF
  intro y hy
  exact hequal y hy x hx

/-- Positive conditioning version, convenient for a source degree event. -/
theorem cond_finset_eq_uniformOfFinset_of_pos [Countable α]
    (μ : Measure α) [IsFiniteMeasure μ] (F : Finset α)
    (hF : 0 < μ (F : Set α))
    (hequal : ∀ x ∈ F, ∀ y ∈ F, μ {x} = μ {y}) :
    ProbabilityTheory.cond μ (F : Set α) = Measure.uniformOfFinset F :=
  cond_finset_eq_uniformOfFinset μ F (ne_of_gt hF) hequal

end CriticalTrees.Probability
