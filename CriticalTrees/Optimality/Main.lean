module

public import CriticalTrees.Optimality.LargeDegree
public import CriticalTrees.Optimality.HeightSubsequence
public import CriticalTrees.Optimality.HeightThresholdLimits

/-! # Optimality of the universal height and width bounds

Source `thm:critical_short_trees0`: for every divergent function, one critical
offspring law realizes both strict limsup-one events. The direct parent-path
counting proof replaces the source stochastic-order/composition argument;
those source arguments remain separate completion obligations.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Optimality

theorem critical_short_wide (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
    ∃ μ : PMF ℕ, Law.IsCritical μ ∧
      Filter.limsup (fun n =>
        (Law.sizeLaw μ n {t : PlaneTree | (t.height : ℝ) < f n * Real.log (n : ℝ)}).toReal)
        (Law.admissibleAtTop μ) = 1 ∧
      Filter.limsup (fun n =>
        (Law.sizeLaw μ n {t : PlaneTree | (n : ℝ) / f n < (t.width : ℝ)}).toReal)
        (Law.admissibleAtTop μ) = 1 := by
  have hg : Tendsto (fun n => f n / 16) atTop atTop :=
    hf.atTop_div_const (by norm_num)
  obtain ⟨μ, hcritical, _, _, m, hm, hadm, hdegree⟩ := large_degree_subsequence _ hg
  obtain ⟨hheight, hwidth⟩ := short_wide_subsequence_of_large_degree μ m hm hadm
    f (fun n => f n / 16) (eventually_height_threshold_parameters f hf m hm)
    (eventually_height_degree_threshold_le f hf m hm) hdegree
  refine ⟨μ, hcritical, ?_, ?_⟩
  · exact Law.sizeLaw_limsup_eq_one_of_subsequence μ
      (fun n => {t : PlaneTree | (t.height : ℝ) < f n * Real.log (n : ℝ)}) m hm hadm hheight
  · exact Law.sizeLaw_limsup_eq_one_of_subsequence μ
      (fun n => {t : PlaneTree | (n : ℝ) / f n < (t.width : ℝ)}) m hm hadm hwidth

end CriticalTrees.Optimality
