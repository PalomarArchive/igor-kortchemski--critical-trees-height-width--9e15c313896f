module

public import CriticalTrees.Cauchy.ExamplesAnalysis
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The explicit tail integral for iterated logarithms

The product includes index zero, whose factor is `1 / x`; thus it is the
coefficient profile divided by `x`. Statements are eventual to avoid all
finite logarithmic singularities.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

theorem iteratedLog_eventually_all_pos (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ j ≤ k, 0 < iteratedLog j x := by
  induction k with
  | zero => simpa only [Nat.le_zero, forall_eq] using iteratedLog_eventually_pos 0
  | succ k hk =>
    filter_upwards [hk, iteratedLog_eventually_pos (k + 1)] with x hx hlast
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · exact hlast
    · exact hx j (by omega)

theorem hasDerivAt_iteratedLog (k : ℕ) {x : ℝ}
    (hx : ∀ j < k, iteratedLog j x ≠ 0) :
    HasDerivAt (iteratedLog k) (∏ j ∈ Finset.range k, (iteratedLog j x)⁻¹) x := by
  induction k with
  | zero => simpa only [iteratedLog, Finset.prod_range_zero] using hasDerivAt_id x
  | succ k hk =>
    have hd := (hk (fun j hj => hx j (by omega))).log (hx k (by omega))
    change HasDerivAt (fun y => Real.log (iteratedLog k y)) _ x
    simpa only [Finset.prod_range_succ, div_eq_mul_inv] using hd

theorem hasDerivAt_neg_inv_iteratedLog (k : ℕ) {x : ℝ}
    (hx : ∀ j ≤ k, iteratedLog j x ≠ 0) :
    HasDerivAt (fun t : ℝ => -(iteratedLog k t)⁻¹)
      ((iteratedLog k x)⁻¹ ^ 2 * ∏ j ∈ Finset.range k, (iteratedLog j x)⁻¹) x := by
  have hd := ((hasDerivAt_iteratedLog k (fun j hj => hx j hj.le)).inv (hx k le_rfl)).neg
  convert hd using 1
  simp only [div_eq_mul_inv, inv_pow]
  ring

/-- The density integrates exactly to the reciprocal of the last logarithm,
once the lower limit is beyond all logarithmic singularities. -/
theorem eventually_integral_Ioi_iteratedLog_tail (k : ℕ) :
    ∀ᶠ a : ℝ in atTop,
      IntegrableOn (fun t : ℝ => (iteratedLog k t)⁻¹ ^ 2 *
        ∏ j ∈ Finset.range k, (iteratedLog j t)⁻¹) (Set.Ioi a) ∧
      (∫ t in Set.Ioi a, (iteratedLog k t)⁻¹ ^ 2 *
        ∏ j ∈ Finset.range k, (iteratedLog j t)⁻¹) = (iteratedLog k a)⁻¹ := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp (iteratedLog_eventually_all_pos k)
  filter_upwards [eventually_ge_atTop A] with a ha
  have hd : ∀ x ∈ Set.Ici a, HasDerivAt (fun t : ℝ => -(iteratedLog k t)⁻¹)
      ((iteratedLog k x)⁻¹ ^ 2 * ∏ j ∈ Finset.range k, (iteratedLog j x)⁻¹) x := by
    intro x hx
    exact hasDerivAt_neg_inv_iteratedLog k (fun j hj => (hA x (ha.trans hx) j hj).ne')
  have hpos : ∀ x ∈ Set.Ioi a, 0 ≤ (iteratedLog k x)⁻¹ ^ 2 *
      ∏ j ∈ Finset.range k, (iteratedLog j x)⁻¹ := by
    intro x hx
    apply mul_nonneg (sq_nonneg _)
    apply Finset.prod_nonneg
    intro j hj
    exact (inv_pos.mpr (hA x (ha.trans hx.le) j (by simpa using (Finset.mem_range.mp hj).le))).le
  have hlim : Tendsto (fun t : ℝ => -(iteratedLog k t)⁻¹) atTop (𝓝 0) := by
    simpa only [neg_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (iteratedLog_tendsto_atTop k)).neg
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim,
    by simpa only [zero_sub, neg_neg] using integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim⟩

end CriticalTrees.Cauchy
