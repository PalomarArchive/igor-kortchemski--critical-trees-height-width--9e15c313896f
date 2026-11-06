module

public import CriticalTrees.Cauchy.TailMeanPositive
public import CriticalTrees.Cauchy.TailMeanIntegral
public import CriticalTrees.Cauchy.TailKernelBand
import Mathlib.Tactic

/-! # The local mass coefficient is negligible compared with the actual tail mean

Each fixed multiplicative band contributes asymptotically its logarithmic
length. The full, genuinely integrable first-moment tail dominates every such
band. Letting the fixed band length grow proves divergence of the reciprocal
ratio without assuming monotonicity of the local mass coefficient.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

/-- A finite band of the nonnegative normalized first-moment kernel is bounded
by the actual full normalized expectation. -/
theorem tail_kernel_band_le_tailFirstMoment (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (n : ℕ) (hn : 1 ≤ n) {z : ℝ} (hz : 0 < z) (c : ℝ) :
    (∫ t in Set.Ioc (1 : ℝ) c,
      ((Nat.floor (t * (n : ℝ)) : ℝ) / (n : ℝ)) *
        ((n : ℝ)^2 * (μ (Nat.floor (t * (n : ℝ)))).toReal / z)) ≤
      tailFirstMoment μ n / z := by
  rw [← integral_scaled_nat_floor_firstMoment_tail μ hm n hn z]
  apply setIntegral_mono_set (integrable_scaled_nat_floor_firstMoment_tail μ hm n hn z)
  · exact Eventually.of_forall fun t => mul_nonneg
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg) hz.le)
  · exact Eventually.of_forall fun _ ht => ht.1

/-- Arbitrarily large logarithmic band contributions force the normalized
actual tail first moment to diverge. -/
theorem tailFirstMoment_div_coefficient_tendsto_atTop (μ : PMF ℕ)
    (hm : Law.IsCritical μ) (L : ℝ → ℝ) (hmeas : Measurable L)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x) (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ)^2) :
    Tendsto (fun n : ℕ => tailFirstMoment μ n / L n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  let c : ℝ := Real.exp (max b 0 + 1)
  have hc : 1 ≤ c := Real.one_le_exp (by positivity)
  have hlog : b < Real.log c := by
    dsimp [c]
    rw [Real.log_exp]
    exact lt_of_le_of_lt (le_max_left b 0) (lt_add_one _)
  have hband := (tail_kernel_band_tendsto_log μ L hmeas hpos hL hmass hc).eventually
    (eventually_gt_nhds hlog)
  have hposN : ∀ᶠ n : ℕ in atTop, 0 < L n :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hpos
  filter_upwards [hband, hposN, eventually_ge_atTop 1] with n hn hp hn1
  exact hn.le.trans (tail_kernel_band_le_tailFirstMoment μ hm n hn1 hp c)

/-- The coefficient-to-tail-mean ratio vanishes; actual positivity is supplied
separately by `IsLocalCauchy.tailFirstMoment_pos`. -/
theorem coefficient_div_tailFirstMoment_tendsto_zero (μ : PMF ℕ)
    (hm : Law.IsCritical μ) (L : ℝ → ℝ) (hmeas : Measurable L)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x) (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ)^2) :
    Tendsto (fun n : ℕ => L n / tailFirstMoment μ n) atTop (𝓝 0) := by
  simpa only [Function.comp_def, inv_div] using
    tendsto_inv_atTop_zero.comp
      (tailFirstMoment_div_coefficient_tendsto_atTop μ hm L hmeas hpos hL hmass)

/-- The independently reviewed source-facing conclusion includes positivity
of every actual denominator, rather than relying on totalized division. -/
theorem local_coefficient_tailFirstMoment (μ : PMF ℕ) (hμ : IsLocalCauchy μ) :
    (∀ x : ℝ, 0 < tailFirstMoment μ x) ∧
      Tendsto (fun n : ℕ => localMassCoefficient μ n / tailFirstMoment μ n)
        atTop (𝓝 0) := by
  refine ⟨hμ.tailFirstMoment_pos, ?_⟩
  obtain ⟨hm, L, hmeas, hpos, hL, hmass⟩ := hμ
  apply (coefficient_div_tailFirstMoment_tendsto_zero μ hm L hmeas hpos hL hmass).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hcoeff : localMassCoefficient μ n = L n := by
    rw [localMassCoefficient, hmass n hn]
    field_simp
  rw [hcoeff]

end CriticalTrees.Cauchy
