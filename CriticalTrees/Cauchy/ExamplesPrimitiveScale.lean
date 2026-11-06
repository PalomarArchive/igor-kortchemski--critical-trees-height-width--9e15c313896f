module

public import CriticalTrees.Cauchy.ScaleComparison

/-! # Computing the integral scale from an eventual primitive -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

/-- A positive eventually differentiable comparison primitive computes the
actual scale, with no regularity required near zero. -/
theorem scaleIntegral_div_of_eventual_primitive (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {D d : ℝ → ℝ} (hD : Tendsto D atTop atTop)
    (hd : ∀ᶠ x : ℝ in atTop, HasDerivAt D (d x) x)
    (hdpos : ∀ᶠ x : ℝ in atTop, 0 < d x)
    (hr : Tendsto (fun x : ℝ => (1 / (x * ellStar μ x)) / d x) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => scaleIntegral μ x / D x) atTop (𝓝 1) := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp (hd.and (hdpos.and (eventually_ge_atTop (1 : ℝ))))
  have hA1 : 1 ≤ A := (hA A le_rfl).2.2
  have hdi : ∀ ⦃b : ℝ⦄, A ≤ b → IntervalIntegrable d volume A b := by
    intro b hb
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    · rw [Set.uIcc_of_le hb]
      intro x hx
      exact (hA x hx.1).1.continuousAt.continuousWithinAt
    · simp only [min_eq_left hb, max_eq_right hb]
      intro x hx
      exact (hA x hx.1.le).1
    · simp only [min_eq_left hb, max_eq_right hb]
      intro x hx
      exact (hA x hx.1.le).2.1.le
  have hui : ∀ ⦃b : ℝ⦄, A ≤ b →
      IntervalIntegrable (fun x => 1 / (x * ellStar μ x)) volume A b := by
    intro b hb
    exact ((continuousOn_scaleIntegrand μ hμ.1 hμ.nonunary).mono
      (fun x hx => show (1 : ℝ) ≤ x from hA1.trans hx.1)).intervalIntegrable_of_Icc hb
  have hint : ∀ b : ℝ, A ≤ b → (∫ t in A..b, d t) = D b - D A := by
    intro b hb
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hdi hb)
    intro x hx
    rw [Set.uIcc_of_le hb] at hx
    exact (hA x hx.1).1
  have hI : Tendsto (fun b : ℝ => ∫ t in A..b, d t) atTop atTop := by
    apply (tendsto_atTop_add_const_right atTop (-(D A)) hD).congr'
    filter_upwards [eventually_ge_atTop A] with b hb
    symm
    simpa only [sub_eq_add_neg] using hint b hb
  have hcomp := Probability.intervalIntegral_div_intervalIntegral_tendsto_one hui hdi
    (fun x hx => (hA x hx).2.1) hI hr
  have hc : Tendsto (fun b : ℝ => D A / D b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hD
  have hmodel : Tendsto (fun b : ℝ => (∫ t in A..b, d t) / D b) atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hc
    simp only [sub_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop A, hD.eventually_gt_atTop 0] with b hb hDb
    rw [hint b hb, sub_div, div_self hDb.ne']
  have hmain := hcomp.mul hmodel
  simp only [one_mul] at hmain
  have htail : Tendsto (fun b : ℝ => (∫ t in A..b, 1 / (t * ellStar μ t)) / D b)
      atTop (𝓝 1) := by
    apply hmain.congr'
    filter_upwards [hI.eventually_gt_atTop 0] with b hb
    exact div_mul_div_cancel₀ hb.ne'
  have hconst : Tendsto (fun b : ℝ => scaleIntegral μ A / D b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hD
  have hsum := hconst.add htail
  simp only [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop A] with b hb
  rw [← add_div]
  congr 1
  exact intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_scaleIntegrand μ hμ.1 hμ.nonunary hA1) (hui hb)

end CriticalTrees.Cauchy
