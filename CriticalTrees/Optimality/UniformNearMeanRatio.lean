module

public import CriticalTrees.Optimality.UniformNearMean
public import CriticalTrees.Probability.ScaledMassRatio

/-! # Same-law near-mean probability ratios from the uniform lattice LLT -/

@[expose] public section

open MeasureTheory Filter CriticalTrees.Probability
open scoped BigOperators Topology

namespace CriticalTrees.Optimality

theorem eventually_uniform_near_mean_mass_ratio
    (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hγhalf : γ < 1 / 2)
    (R η : ℝ) (hR : 0 ≤ R) (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ p : PMF ℤ,
      Integrable (fun z : ℤ => |(z : ℝ)| ^ 3) p.toMeasure →
      γ < (p (-1)).toReal → γ < (p 0).toReal →
      (∫ z : ℤ, (z : ℝ) ^ 2 ∂p.toMeasure) < α →
      (∫ z : ℤ, |(z : ℝ)| ^ 3 ∂p.toMeasure) < β →
      ∀ k l : ℤ,
        |(k : ℝ) - (m : ℝ) * integerMean p| ≤ R →
        |(l : ℝ) - ((m - 1 : ℕ) : ℝ) * integerMean p| ≤ R →
        0 < ((Measure.pi (fun _ : Fin (m - 1) => p.toMeasure))
          {ω | (∑ i, ω i) = l}).toReal ∧
        ((Measure.pi (fun _ : Fin m => p.toMeasure)) {ω | (∑ i, ω i) = k}).toReal /
          ((Measure.pi (fun _ : Fin (m - 1) => p.toMeasure)) {ω | (∑ i, ω i) = l}).toReal ≤
            1 + η := by
  obtain ⟨C, hC, N, hnear⟩ := uniform_local_limit_near_center α β γ hα hβ hγ hγhalf
  let g : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let s : ℝ := Real.sqrt (γ / 2)
  let e : ℝ := min (g / 2) (η * g / 4)
  have hg : 0 < g := by dsimp [g]; positivity
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have heg : e < g := (min_le_left _ _).trans_lt (by linarith)
  have hsmall : 2 * e ≤ η * (g - e) := by
    have h₁ : e ≤ g / 2 := min_le_left _ _
    have h₂ : e ≤ η * g / 4 := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left (show g / 2 ≤ g - e by linarith) hη.le
    nlinarith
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
  obtain ⟨M, hM⟩ := eventually_atTop.1 (herr.eventually_le_const he)
  filter_upwards [eventually_ge_atTop (M + N + 2)] with m hm
  intro p h3 hminus hzero hsecond hthird k l hk hl
  have hmM : M ≤ m := by omega
  have hmM' : M ≤ m - 1 := by omega
  have hmN : N < m := by omega
  have hmN' : N < m - 1 := by omega
  have hmpos : 0 < m - 1 := by omega
  have hvar : γ / 2 ≤ integerVariance p :=
    centered_sq_lower_bound_of_adjacent_atoms p (integerMean p) γ
      (integrable_intCast_of_abs_cube h3) (integrable_intCast_sq_of_abs_cube h3)
      hγ.le hminus.le hzero.le
  have hσ : 0 < Real.sqrt (integerVariance p) :=
    Real.sqrt_pos.2 (lt_of_lt_of_le (by positivity) hvar)
  have hu : 0 < Real.sqrt ((m - 1 : ℕ) : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast hmpos)
  have hut : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le m 1)
  have hPe := (hnear p h3 hminus hzero hsecond hthird R hR m hmN k hk).trans (hM m hmM)
  have hQe := (hnear p h3 hminus hzero hsecond hthird R hR (m - 1) hmN' l hl).trans
    (hM (m - 1) hmM')
  exact mass_ratio_le_of_scaled_errors ENNReal.toReal_nonneg hσ hu hut hη.le heg hsmall hPe hQe

end CriticalTrees.Optimality
