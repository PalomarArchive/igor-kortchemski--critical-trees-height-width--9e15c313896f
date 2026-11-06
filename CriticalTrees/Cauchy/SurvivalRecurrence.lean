module

public import CriticalTrees.Cauchy.SurvivalDefinitions
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Survival recursion for the actual Bienaymé law

These identities hold for every offspring PMF. No criticality or Cauchy
assumption is needed to pass from extinction to survival probabilities.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CriticalTrees.Cauchy

@[simp] theorem pgf_zero (μ : PMF ℕ) : pgf μ 0 = (μ 0).toReal := by
  simp [pgf, offspringGF_zero, PMF.toMeasure_apply_singleton]

@[simp] theorem pgf_one (μ : PMF ℕ) : pgf μ 1 = 1 := by
  simp [pgf, offspringGF_one]

@[simp] theorem ell_zero (μ : PMF ℕ) : ell μ 0 = 0 := by
  simp [ell]

@[simp] theorem ell_one (μ : PMF ℕ) : ell μ 1 = (μ 0).toReal := by
  simp [ell]

theorem pgf_nonneg (μ : PMF ℕ) (s : ℝ) : 0 ≤ pgf μ s :=
  ENNReal.toReal_nonneg

theorem pgf_le_one (μ : PMF ℕ) {s : ℝ} (hs : s ≤ 1) : pgf μ s ≤ 1 := by
  have h := offspringGF_mono μ.toMeasure
    (show ENNReal.ofReal s ≤ 1 by simpa using ENNReal.ofReal_le_ofReal hs)
  rw [offspringGF_one] at h
  simpa only [pgf, ENNReal.toReal_one] using ENNReal.toReal_mono (by simp) h

theorem survival_nonneg (μ : PMF ℕ) (n : ℕ) : 0 ≤ survival μ n :=
  ENNReal.toReal_nonneg

theorem survival_le_one (μ : PMF ℕ) (n : ℕ) : survival μ n ≤ 1 := by
  simpa only [survival, ENNReal.toReal_one] using
    ENNReal.toReal_mono (by simp)
      (show LocallyFinite.bienaymeLaw μ.toMeasure (LocallyFinite.extinctBy n)ᶜ ≤ 1 from
        prob_le_one)

@[simp] theorem survival_zero (μ : PMF ℕ) : survival μ 0 = 1 := by
  simp [survival, LocallyFinite.extinctBy_zero]

/-- Real survival is exactly one minus the actual extinction probability. -/
theorem survival_eq_one_sub_extinction (μ : PMF ℕ) (n : ℕ) :
    survival μ n = 1 -
      (LocallyFinite.bienaymeLaw μ.toMeasure (LocallyFinite.extinctBy n)).toReal := by
  simpa only [survival, Measure.real] using
    (probReal_compl_eq_one_sub (μ := LocallyFinite.bienaymeLaw μ.toMeasure)
      (LocallyFinite.measurableSet_extinctBy n))

/-- Re-embedding the complement recovers the ENNReal extinction probability. -/
theorem ofReal_one_sub_survival (μ : PMF ℕ) (n : ℕ) :
    ENNReal.ofReal (1 - survival μ n) =
      LocallyFinite.bienaymeLaw μ.toMeasure (LocallyFinite.extinctBy n) := by
  rw [survival_eq_one_sub_extinction, sub_sub_cancel]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- The actual one-generation recursion, before introducing the residual. -/
theorem survival_succ_pgf (μ : PMF ℕ) (n : ℕ) :
    survival μ (n + 1) = 1 - pgf μ (1 - survival μ n) := by
  rw [survival_eq_one_sub_extinction, LocallyFinite.bienaymeLaw_extinctBy_succ,
    pgf, ofReal_one_sub_survival]

/-- The source survival recursion, valid even without criticality and at zero
survival probability. -/
theorem survival_succ (μ : PMF ℕ) (n : ℕ) :
    survival μ (n + 1) = survival μ n * (1 - ell μ (survival μ n)) := by
  rw [survival_succ_pgf]
  by_cases hQ : survival μ n = 0
  · simp [hQ]
  · unfold ell
    field_simp [hQ]
    ring

/-- Survival decreases as the required generation increases. -/
theorem antitone_survival (μ : PMF ℕ) : Antitone (survival μ) := by
  intro m n hmn
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (Set.compl_subset_compl.mpr (LocallyFinite.monotone_extinctBy hmn)))

end CriticalTrees.Cauchy
