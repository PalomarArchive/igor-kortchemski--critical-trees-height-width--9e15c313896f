module

public import CriticalTrees.Cauchy.ExamplesLawLogPower
public import CriticalTrees.Probability.SlowVariationMovingRatio

/-! # A coefficient-to-tail bridge for measurable comparison profiles

This generic helper separates the series calculation from the offspring law.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

theorem tailFirstMoment_div_of_coefficient_tail_equivalent
    (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {L R : ℝ → ℝ}
    (hRmeas : Measurable R) (hRpos : ∀ᶠ x : ℝ in atTop, 0 < R x)
    (hRslow : StableTrees.SlowlyVarying R)
    (hs : Summable (fun n : ℕ => L n / (n : ℝ)))
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < L n / (n : ℝ))
    (hseries : Tendsto (fun N : ℕ => (∑' j : ℕ, L (j + N : ℕ) / (j + N : ℕ)) / R N)
      atTop (𝓝 1))
    (hcoeff : Tendsto (fun n : ℕ => localMassCoefficient μ n / L n) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => tailFirstMoment μ x / R x) atTop (𝓝 1) := by
  have hμs : Summable (fun n : ℕ => (n : ℝ) * (μ n).toReal) := by
    simpa only [show ∀ n : ℕ, (0 : ℝ) ≤ n from Nat.cast_nonneg, ite_true] using
      summable_tailFirstMoment_series μ hμ.1 0
  have hr : Tendsto (fun n : ℕ => ((n : ℝ) * (μ n).toReal) / (L n / (n : ℝ)))
      atTop (𝓝 1) := by
    apply hcoeff.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    unfold localMassCoefficient
    field_simp
  have htail := summable_tail_ratio_tendsto_one hμs hs hpos hr
  have hn : Tendsto (fun N : ℕ => tailFirstMoment μ N / R N) atTop (𝓝 1) := by
    have hh := htail.mul hseries
    simp only [one_mul] at hh
    apply hh.congr'
    obtain ⟨M, hM⟩ := eventually_atTop.mp hpos
    filter_upwards [eventually_ge_atTop M] with N hN
    have hsN := (summable_nat_add_iff N).2 hs
    have hp : 0 < ∑' j : ℕ, L (j + N : ℕ) / (j + N : ℕ) :=
      hsN.tsum_pos (fun j => (hM (j + N) (by omega)).le) 0 (hM (0 + N) (by omega))
    rw [tailFirstMoment_nat_eq_shifted_tsum μ hμ.1]
    exact div_mul_div_cancel₀ hp.ne'
  have hceil := Probability.slowlyVarying_ratio_of_tendsto_factor hRmeas hRpos hRslow
    tendsto_id tendsto_nat_ceil_div_atTop zero_lt_one
  have hceil' : Tendsto (fun x : ℝ => R (Nat.ceil x) / R x) atTop (𝓝 1) := by
    apply hceil.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [id_eq]
    rw [div_mul_cancel₀ _ hx.ne']
  have hh := (hn.comp tendsto_nat_ceil_atTop).mul hceil'
  simp only [one_mul] at hh
  apply hh.congr'
  filter_upwards [(tendsto_natCast_atTop_atTop.comp tendsto_nat_ceil_atTop).eventually hRpos] with x hx
  simp only [Function.comp_def]
  rw [tailFirstMoment_nat_ceil μ hμ.1]
  exact div_mul_div_cancel₀ hx.ne'

theorem ellStar_div_of_tailFirstMoment_equivalent (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {R : ℝ → ℝ}
    (hT : Tendsto (fun x : ℝ => tailFirstMoment μ x / R x) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => ellStar μ x / R x) atTop (𝓝 1) := by
  have hh := (ellStar_div_tailFirstMoment_tendsto_one μ hμ).mul hT
  simp only [one_mul] at hh
  exact hh.congr' (Eventually.of_forall fun x => div_mul_div_cancel₀ (hμ.tailFirstMoment_pos x).ne')

end CriticalTrees.Cauchy
