module

public import CriticalTrees.Cauchy.ExamplesIteratedLogTail
public import CriticalTrees.Cauchy.ExamplesPrimitiveScale

/-! # Computing the integral scale in Example 2 -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

noncomputable def iteratedLogScaleDerivative (k : ℕ) (x : ℝ) : ℝ :=
  (iteratedLog k x + ∏ j ∈ Finset.Ico 2 k, (iteratedLog j x)⁻¹) / x

theorem hasDerivAt_log_mul_iteratedLog {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx : ∀ j ≤ k, 0 < iteratedLog j x) :
    HasDerivAt (fun t : ℝ => Real.log t * iteratedLog k t)
      (iteratedLogScaleDerivative k x) x := by
  have hxpos : 0 < x := hx 0 (by omega)
  have hlogpos : 0 < Real.log x := hx 1 (by omega)
  have hsplit : (∏ j ∈ Finset.range k, (iteratedLog j x)⁻¹) =
      x⁻¹ * (Real.log x)⁻¹ * ∏ j ∈ Finset.Ico 2 k, (iteratedLog j x)⁻¹ := by
    symm
    simpa only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
      iteratedLog_zero, show iteratedLog 1 x = Real.log x from rfl] using
      Finset.prod_range_mul_prod_Ico (fun j => (iteratedLog j x)⁻¹) hk
  have hd := (Real.hasDerivAt_log hxpos.ne').mul
    (hasDerivAt_iteratedLog k (fun j hj => (hx j hj.le).ne'))
  convert hd using 1
  rw [hsplit]
  dsimp only [iteratedLogScaleDerivative]
  field_simp [hxpos.ne', hlogpos.ne']

theorem iteratedLogScaleDerivative_div_density_tendsto (k : ℕ) :
    Tendsto (fun x : ℝ => iteratedLogScaleDerivative k x / (iteratedLog k x / x))
      atTop (𝓝 1) := by
  have hprod := tendsto_finsetProd (Finset.Ico 2 k) (fun j _ =>
    tendsto_inv_atTop_zero.comp (iteratedLog_tendsto_atTop j))
  have hratio := hprod.div_atTop (iteratedLog_tendsto_atTop k)
  have hmain := hratio.const_add 1
  simp only [add_zero] at hmain
  apply hmain.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), iteratedLog_eventually_pos k] with x hx hkx
  simp only [Function.comp_def]
  dsimp only [iteratedLogScaleDerivative]
  field_simp [hx.ne', hkx.ne']

theorem iteratedLog_scaleIntegral_of_ellStar (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {k : ℕ} (hk : 2 ≤ k)
    (hell : Tendsto (fun x : ℝ => ellStar μ x / (iteratedLog k x)⁻¹) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => scaleIntegral μ x / (Real.log x * iteratedLog k x))
      atTop (𝓝 1) := by
  have hD : Tendsto (fun x : ℝ => Real.log x * iteratedLog k x) atTop atTop :=
    Real.tendsto_log_atTop.atTop_mul_atTop₀ (iteratedLog_tendsto_atTop k)
  have hd : ∀ᶠ x : ℝ in atTop, HasDerivAt (fun t : ℝ => Real.log t * iteratedLog k t)
      (iteratedLogScaleDerivative k x) x := by
    filter_upwards [iteratedLog_eventually_all_pos k] with x hx
    exact hasDerivAt_log_mul_iteratedLog hk hx
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < iteratedLogScaleDerivative k x := by
    filter_upwards [iteratedLog_eventually_all_pos k] with x hx
    have hprod : 0 ≤ ∏ j ∈ Finset.Ico 2 k, (iteratedLog j x)⁻¹ :=
      Finset.prod_nonneg (fun j hj => (inv_pos.mpr (hx j (Finset.mem_Ico.mp hj).2.le)).le)
    exact div_pos (add_pos_of_pos_of_nonneg (hx k le_rfl) hprod) (hx 0 (by omega))
  have hu : Tendsto (fun x : ℝ => (1 / (x * ellStar μ x)) / (iteratedLog k x / x))
      atTop (𝓝 1) := by
    have hi := hell.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
    simp only [inv_div, inv_one] at hi
    apply hi.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ), iteratedLog_eventually_pos k] with x hx hkx
    have he := ellStar_pos μ hμ.1 hμ.nonunary hx
    field_simp [(zero_lt_one.trans_le hx).ne', he.ne', hkx.ne']
  have hr := hu.div (iteratedLogScaleDerivative_div_density_tendsto k)
    (one_ne_zero : (1 : ℝ) ≠ 0)
  simp only [div_one] at hr
  apply scaleIntegral_div_of_eventual_primitive μ hμ hD hd hpos
  apply hr.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), iteratedLog_eventually_pos k] with x hx hkx
  exact div_div_div_cancel_right₀ (div_ne_zero hkx.ne' hx.ne') _ _

/-- Example 2, the actual integral scale. -/
theorem example2_scaleIntegral (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {k : ℕ} (hk : 2 ≤ k)
    (hcoeff : Tendsto (fun n : ℕ => localMassCoefficient μ n /
      iteratedLogCoefficient k n) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => scaleIntegral μ x / (Real.log x * iteratedLog k x))
      atTop (𝓝 1) :=
  iteratedLog_scaleIntegral_of_ellStar μ hμ hk (example2_ellStar μ hμ hk hcoeff)

end CriticalTrees.Cauchy
