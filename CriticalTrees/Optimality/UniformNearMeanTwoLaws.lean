module

public import CriticalTrees.Optimality.UniformNearMean
public import CriticalTrees.Probability.TwoScaleMassRatio

/-! # A uniform coarse near-mean mass ratio for two different laws -/

@[expose] public section

open MeasureTheory Filter CriticalTrees.Probability
open scoped BigOperators Topology

namespace CriticalTrees.Optimality

theorem exists_eventually_uniform_two_law_near_mean_mass_ratio
    (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hγhalf : γ < 1 / 2)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ m : ℕ in atTop, ∀ p q : PMF ℤ,
      Integrable (fun z : ℤ => |(z : ℝ)| ^ 3) p.toMeasure →
      γ < (p (-1)).toReal → γ < (p 0).toReal →
      (∫ z : ℤ, (z : ℝ) ^ 2 ∂p.toMeasure) < α →
      (∫ z : ℤ, |(z : ℝ)| ^ 3 ∂p.toMeasure) < β →
      Integrable (fun z : ℤ => |(z : ℝ)| ^ 3) q.toMeasure →
      γ < (q (-1)).toReal → γ < (q 0).toReal →
      (∫ z : ℤ, (z : ℝ) ^ 2 ∂q.toMeasure) < α →
      (∫ z : ℤ, |(z : ℝ)| ^ 3 ∂q.toMeasure) < β →
      ∀ k l : ℤ,
        |(k : ℝ) - (m : ℝ) * integerMean p| ≤ R →
        |(l : ℝ) - ((m - 1 : ℕ) : ℝ) * integerMean q| ≤ R →
        0 < ((Measure.pi (fun _ : Fin (m - 1) => q.toMeasure))
          {ω | (∑ i, ω i) = l}).toReal ∧
        ((Measure.pi (fun _ : Fin m => p.toMeasure)) {ω | (∑ i, ω i) = k}).toReal /
          ((Measure.pi (fun _ : Fin (m - 1) => q.toMeasure)) {ω | (∑ i, ω i) = l}).toReal ≤ A := by
  obtain ⟨C, hC, N, hnear⟩ := uniform_local_limit_near_center α β γ hα hβ hγ hγhalf
  let g : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let s : ℝ := Real.sqrt (γ / 2)
  have hg : 0 < g := by dsimp [g]; positivity
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  refine ⟨3 * Real.sqrt α / s, by positivity, ?_⟩
  have hroot : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hfirst : Tendsto (fun n : ℕ => C / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hroot
  have hfrac : Tendsto (fun n : ℕ => R / (s * Real.sqrt (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop hs hroot)
  have herr : Tendsto (fun n : ℕ => C / Real.sqrt (n : ℝ) +
      g * ((R / (s * Real.sqrt (n : ℝ))) ^ 2 / 2)) atTop (𝓝 0) := by
    have h := hfirst.add (((hfrac.pow 2).div_const 2).const_mul g)
    have hz : (0 : ℝ) + g * (0 ^ 2 / 2) = 0 := by ring
    rw [hz] at h
    exact h
  obtain ⟨M, hM⟩ := eventually_atTop.1 (herr.eventually_le_const (half_pos hg))
  filter_upwards [eventually_ge_atTop (M + N + 2)] with m hm
  intro p q hp3 hpminus hpzero hpsecond hpthird hq3 hqminus hqzero hqsecond hqthird k l hk hl
  have hmM : M ≤ m := by omega
  have hmM' : M ≤ m - 1 := by omega
  have hmN : N < m := by omega
  have hmN' : N < m - 1 := by omega
  have hmpos : 0 < m - 1 := by omega
  have hpvar : γ / 2 ≤ integerVariance p :=
    centered_sq_lower_bound_of_adjacent_atoms p (integerMean p) γ
      (integrable_intCast_of_abs_cube hp3) (integrable_intCast_sq_of_abs_cube hp3)
      hγ.le hpminus.le hpzero.le
  have hqvar : γ / 2 ≤ integerVariance q :=
    centered_sq_lower_bound_of_adjacent_atoms q (integerMean q) γ
      (integrable_intCast_of_abs_cube hq3) (integrable_intCast_sq_of_abs_cube hq3)
      hγ.le hqminus.le hqzero.le
  have hσp : 0 < Real.sqrt (integerVariance p) :=
    Real.sqrt_pos.2 (lt_of_lt_of_le (by positivity) hpvar)
  have hσq : 0 < Real.sqrt (integerVariance q) :=
    Real.sqrt_pos.2 (lt_of_lt_of_le (by positivity) hqvar)
  have hσplo : s ≤ Real.sqrt (integerVariance p) := Real.sqrt_le_sqrt hpvar
  have hqvarhi : integerVariance q ≤ α :=
    (variance_le_integral_sq q (integrable_intCast_of_abs_cube hq3)
      (integrable_intCast_sq_of_abs_cube hq3)).trans hqsecond.le
  have hσqhi : Real.sqrt (integerVariance q) ≤ Real.sqrt α := Real.sqrt_le_sqrt hqvarhi
  have hu : 0 < Real.sqrt ((m - 1 : ℕ) : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast hmpos)
  have hut : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le m 1)
  have hPe := (hnear p hp3 hpminus hpzero hpsecond hpthird R hR m hmN k hk).trans (hM m hmM)
  have hQe := (hnear q hq3 hqminus hqzero hqsecond hqthird R hR (m - 1) hmN' l hl).trans
    (hM (m - 1) hmM')
  obtain ⟨hQ, hratio⟩ := mass_ratio_le_of_two_scaled_half_errors ENNReal.toReal_nonneg
    hσp hσq hu hut hg hPe hQe
  refine ⟨hQ, hratio.trans ?_⟩
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hσqhi (by norm_num)) hs hσplo

end CriticalTrees.Optimality
