module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform lower concentration for finite iid coordinate subsets

The probability space is the genuine finite product of an offspring PMF.
The bounded observable is centered at its actual integral under that PMF.
A positive variance proxy avoids special conventions for a constant observable.
The final lower-tail estimate is uniform over every subset of the coordinates,
including the empty subset. No bound on an unbounded offspring upper tail is
asserted here.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace CriticalTrees.Probability

/-- A strictly positive upper proxy for the Hoeffding sub-Gaussian parameter. -/
noncomputable def concentrationProxy (a b : ℝ) : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2 + 1

theorem concentrationProxy_pos (a b : ℝ) : 0 < (concentrationProxy a b : ℝ) := by
  simp only [concentrationProxy, NNReal.coe_add, NNReal.coe_one]
  positivity

/-- Bounded observables have their usual finite expectation under the actual law. -/
theorem integrable_bounded_observable (μ : PMF ℕ) (g : ℕ → ℝ) (a b : ℝ)
    (hg : ∀ k, g k ∈ Set.Icc a b) : Integrable g μ.toMeasure :=
  Integrable.of_mem_Icc a b (measurable_of_countable g).aemeasurable
    (Filter.Eventually.of_forall hg)

/-- Hoeffding's lemma for the centered bounded observable with a positive proxy. -/
theorem hasSubgaussian_bounded_centered (μ : PMF ℕ) (g : ℕ → ℝ) (a b : ℝ)
    (hg : ∀ k, g k ∈ Set.Icc a b) :
    HasSubgaussianMGF (fun k => g k - ∫ j, g j ∂μ.toMeasure)
      (concentrationProxy a b) μ.toMeasure := by
  have hbase := hasSubgaussianMGF_of_mem_Icc
    (μ := μ.toMeasure) (X := g) (a := a) (b := b)
    (measurable_of_countable g).aemeasurable (Filter.Eventually.of_forall hg)
  refine ⟨hbase.integrable_exp_mul, fun t => (hbase.mgf_le t).trans ?_⟩
  apply Real.exp_le_exp.mpr
  simp only [concentrationProxy, NNReal.coe_add, NNReal.coe_one]
  nlinarith [sq_nonneg t]

/-- Each actual coordinate has the centered negative-observable sub-Gaussian
bound. The finite product marginal is proved by measurePreserving_eval. -/
theorem hasSubgaussian_iid_negative_centered (μ : PMF ℕ) (g : ℕ → ℝ) (a b : ℝ)
    (hg : ∀ k, g k ∈ Set.Icc a b) (n : ℕ) (i : Fin n) :
    HasSubgaussianMGF
      (fun ω : Fin n → ℕ => -(g (ω i) - ∫ j, g j ∂μ.toMeasure))
      (concentrationProxy a b) (Measure.pi fun _ : Fin n => μ.toMeasure) := by
  have hneg : HasSubgaussianMGF
      (fun k => -(g k - ∫ j, g j ∂μ.toMeasure))
      (concentrationProxy a b) μ.toMeasure :=
    (hasSubgaussian_bounded_centered μ g a b hg).neg
  have hpres := measurePreserving_eval (fun _ : Fin n => μ.toMeasure) i
  have hmap : HasSubgaussianMGF
      (fun k => -(g k - ∫ j, g j ∂μ.toMeasure))
      (concentrationProxy a b)
      ((Measure.pi fun _ : Fin n => μ.toMeasure).map (Function.eval i)) := by
    rw [hpres.map_eq]
    exact hneg
  exact HasSubgaussianMGF.of_map
    (Y := Function.eval i)
    (X := fun k : ℕ => -(g k - ∫ j, g j ∂μ.toMeasure))
    (μ := Measure.pi fun _ : Fin n => μ.toMeasure)
    (c := concentrationProxy a b) hpres.measurable.aemeasurable hmap

/-- A lower deviation for any finite coordinate subset has the genuine iid
Hoeffding bound. The zero-cardinality denominator gives the harmless bound 1. -/
theorem iid_subset_centered_lower_tail (μ : PMF ℕ) (g : ℕ → ℝ) (a b : ℝ)
    (hg : ∀ k, g k ∈ Set.Icc a b) (n : ℕ) (I : Finset (Fin n))
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => μ.toMeasure).real
      {ω | (∑ i ∈ I, g (ω i)) - (I.card : ℝ) * (∫ j, g j ∂μ.toMeasure) ≤ -t} ≤
      Real.exp (-t ^ 2 / (2 * ((I.card : ℝ) * (concentrationProxy a b : ℝ)))) := by
  let X : Fin n → (Fin n → ℕ) → ℝ :=
    fun i ω => -(g (ω i) - ∫ j, g j ∂μ.toMeasure)
  have hindep : iIndepFun X (Measure.pi fun _ : Fin n => μ.toMeasure) :=
    iIndepFun_pi (μ := fun _ : Fin n => μ.toMeasure)
      (X := fun _ : Fin n => fun k : ℕ => -(g k - ∫ j, g j ∂μ.toMeasure))
      (fun _ => (measurable_of_countable _).aemeasurable)
  have hsub : ∀ i ∈ I, HasSubgaussianMGF (X i) (concentrationProxy a b)
      (Measure.pi fun _ : Fin n => μ.toMeasure) := by
    intro i _
    exact hasSubgaussian_iid_negative_centered μ g a b hg n i
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hindep (c := fun _ => concentrationProxy a b) hsub ht
  have hevent :
      {ω : Fin n → ℕ |
        (∑ i ∈ I, g (ω i)) - (I.card : ℝ) * (∫ j, g j ∂μ.toMeasure) ≤ -t} =
      {ω | t ≤ ∑ i ∈ I, X i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, X, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul]
    constructor <;> intro hω <;> linarith
  rw [hevent]
  simpa only [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast] using h

/-- Uniform concentration at a threshold proportional to the whole sample size.
The subset may contain any number of coordinates up to `n`, including zero. -/
theorem iid_subset_lower_tail_uniform (μ : PMF ℕ) (g : ℕ → ℝ) (a b : ℝ)
    (hg : ∀ k, g k ∈ Set.Icc a b) {η : ℝ} (hη : 0 < η)
    (n : ℕ) (hn : 1 ≤ n) (I : Finset (Fin n)) :
    (Measure.pi fun _ : Fin n => μ.toMeasure).real
      {ω | (∑ i ∈ I, g (ω i)) - (I.card : ℝ) * (∫ j, g j ∂μ.toMeasure) ≤
        -η * (n : ℝ)} ≤
      Real.exp (-(η ^ 2 / (2 * (concentrationProxy a b : ℝ))) * (n : ℝ)) := by
  have hnreal : 0 < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hC := concentrationProxy_pos a b
  by_cases hI : I = ∅
  · have hpositive : 0 < η * (n : ℝ) := mul_pos hη hnreal
    have hempty :
        {ω : Fin n → ℕ | (∑ i ∈ I, g (ω i)) -
          (I.card : ℝ) * (∫ j, g j ∂μ.toMeasure) ≤ -η * (n : ℝ)} = ∅ := by
      ext ω
      simp only [hI, Finset.sum_empty, Finset.card_empty, Nat.cast_zero,
        zero_mul, sub_self, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      nlinarith [hpositive]
    rw [hempty, Measure.real_def, measure_empty, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  have hcardpos : 0 < (I.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI))
  have hcardle : (I.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show I.card ≤ n by simpa using Finset.card_le_univ I)
  have hden : 0 < 2 * ((I.card : ℝ) * (concentrationProxy a b : ℝ)) := by positivity
  have hdenle : 2 * ((I.card : ℝ) * (concentrationProxy a b : ℝ)) ≤
      2 * ((n : ℝ) * (concentrationProxy a b : ℝ)) := by gcongr
  have hquot := div_le_div_of_nonneg_left (sq_nonneg (η * (n : ℝ))) hden hdenle
  have hrate :
      -(η * (n : ℝ)) ^ 2 / (2 * ((I.card : ℝ) * (concentrationProxy a b : ℝ))) ≤
        -(η ^ 2 / (2 * (concentrationProxy a b : ℝ))) * (n : ℝ) := by
    calc
      _ ≤ -(η * (n : ℝ)) ^ 2 /
          (2 * ((n : ℝ) * (concentrationProxy a b : ℝ))) := by
        simpa only [neg_div] using neg_le_neg hquot
      _ = _ := by
        field_simp [hnreal.ne', hC.ne']
  have htail := iid_subset_centered_lower_tail μ g a b hg n I
    (mul_nonneg hη.le (Nat.cast_nonneg n))
  simp only [neg_mul] at htail hrate ⊢
  exact htail.trans (Real.exp_le_exp.mpr hrate)

/-- A positive exponential decay constant works for every coordinate subset. -/
theorem exists_uniform_iid_lower_tail_rate (μ : PMF ℕ) (g : ℕ → ℝ) (a b : ℝ)
    (hg : ∀ k, g k ∈ Set.Icc a b) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ I : Finset (Fin n),
      (Measure.pi fun _ : Fin n => μ.toMeasure).real
        {ω | (∑ i ∈ I, g (ω i)) - (I.card : ℝ) * (∫ j, g j ∂μ.toMeasure) ≤
          -η * (n : ℝ)} ≤ Real.exp (-c * (n : ℝ)) := by
  refine ⟨η ^ 2 / (2 * (concentrationProxy a b : ℝ)), ?_, ?_⟩
  · exact div_pos (sq_pos_of_pos hη) (mul_pos zero_lt_two (concentrationProxy_pos a b))
  · intro n hn I
    exact iid_subset_lower_tail_uniform μ g a b hg hη n hn I

end CriticalTrees.Probability
