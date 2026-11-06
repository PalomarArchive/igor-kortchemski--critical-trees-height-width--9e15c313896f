module

public import CriticalTrees.Cauchy.ExamplesIteratedLog
public import CriticalTrees.Cauchy.ExamplesTailComparison
public import CriticalTrees.Cauchy.ExamplesExistence
public import Mathlib.Analysis.SumIntegralComparisons

/-! # The iterated-log coefficient and its integrable decreasing density -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

/-- The source profile: the reciprocal square of the last logarithm, times
the reciprocals of logarithms numbered one through `k - 1`. -/
noncomputable def iteratedLogCoefficient (k : ℕ) (x : ℝ) : ℝ :=
  (iteratedLog k x)⁻¹ ^ 2 * ∏ j ∈ Finset.Ico 1 k, (iteratedLog j x)⁻¹

noncomputable def iteratedLogDensity (k : ℕ) (x : ℝ) : ℝ :=
  (iteratedLog k x)⁻¹ ^ 2 * ∏ j ∈ Finset.range k, (iteratedLog j x)⁻¹

/-- The inverse-square notation is exactly the source's real power `-2`. -/
theorem iteratedLogCoefficient_eq_source (k : ℕ) (x : ℝ) :
    iteratedLogCoefficient k x =
      (iteratedLog k x) ^ (-2 : ℝ) * ∏ j ∈ Finset.Ico 1 k, (iteratedLog j x)⁻¹ := by
  simp only [iteratedLogCoefficient, Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat, inv_pow]

theorem iteratedLogDensity_eq_div {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    iteratedLogDensity k x = iteratedLogCoefficient k x / x := by
  rw [iteratedLogDensity, Finset.prod_range_eq_mul_Ico _ (by omega : 0 < k)]
  simp only [iteratedLog_zero, iteratedLogCoefficient, div_eq_mul_inv]
  ring

theorem measurable_iteratedLog (k : ℕ) : Measurable (iteratedLog k) := by
  induction k with
  | zero => exact measurable_id
  | succ k hk => exact Real.measurable_log.comp hk

theorem measurable_iteratedLogCoefficient (k : ℕ) : Measurable (iteratedLogCoefficient k) :=
  ((measurable_iteratedLog k).inv.pow_const 2).mul
    ((Finset.Ico 1 k).measurable_prod (fun j _ => (measurable_iteratedLog j).inv))

theorem iteratedLogCoefficient_eventually_pos (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, 0 < iteratedLogCoefficient k x := by
  filter_upwards [iteratedLog_eventually_all_pos k] with x hx
  apply mul_pos (pow_pos (inv_pos.mpr (hx k le_rfl)) 2)
  apply Finset.prod_pos
  intro j hj
  exact inv_pos.mpr (hx j (Finset.mem_Ico.mp hj).2.le)

theorem iteratedLogCoefficient_slowlyVarying {k : ℕ} (hk : 1 ≤ k) :
    StableTrees.SlowlyVarying (iteratedLogCoefficient k) := by
  intro c hc
  have hfirst := ((iteratedLog_slowlyVarying hk c hc).inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).pow 2
  have hprod := tendsto_finsetProd (Finset.Ico 1 k) (fun j hj =>
    (iteratedLog_slowlyVarying (Finset.mem_Ico.mp hj).1 c hc).inv₀ (one_ne_zero : (1 : ℝ) ≠ 0))
  simp only [inv_div, inv_one, one_pow, Finset.prod_const_one] at hfirst hprod
  have hmain := hfirst.mul hprod
  simp only [one_mul] at hmain
  apply hmain.congr'
  filter_upwards [] with x
  simp only [iteratedLogCoefficient,
    Finset.prod_inv_distrib, inv_pow, div_eq_mul_inv, mul_inv_rev, inv_inv]
  simp only [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  ring

theorem iteratedLog_le_of_pos (k : ℕ) {x y : ℝ}
    (hx : ∀ j < k, 0 < iteratedLog j x) (hxy : x ≤ y) :
    iteratedLog k x ≤ iteratedLog k y := by
  induction k with
  | zero => exact hxy
  | succ k hk =>
    exact Real.log_le_log (hx k (by omega)) (hk (fun j hj => hx j (by omega)))

theorem iteratedLogDensity_antitoneOn (k : ℕ) {a : ℝ}
    (ha : ∀ x ≥ a, ∀ j ≤ k, 0 < iteratedLog j x) :
    AntitoneOn (iteratedLogDensity k) (Set.Ici a) := by
  intro x hx y hy hxy
  have hinv : ∀ j ≤ k, (iteratedLog j y)⁻¹ ≤ (iteratedLog j x)⁻¹ := by
    intro j hj
    apply inv_anti₀ (ha x hx j hj)
    exact iteratedLog_le_of_pos j (fun i hi => ha x hx i (by omega)) hxy
  apply mul_le_mul
    (pow_le_pow_left₀ (inv_pos.mpr (ha y hy k le_rfl)).le (hinv k le_rfl) 2)
    (Finset.prod_le_prod₀ (fun j hj => (inv_pos.mpr (ha y hy j (Finset.mem_range.mp hj).le)).le)
      (fun j hj => hinv j (Finset.mem_range.mp hj).le))
    (Finset.prod_nonneg (fun j hj => (inv_pos.mpr (ha y hy j (Finset.mem_range.mp hj).le)).le))
    (sq_nonneg _)

theorem summable_iteratedLogDensity (k : ℕ) :
    Summable (fun n : ℕ => iteratedLogDensity k n) := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp (iteratedLog_eventually_all_pos k)
  obtain ⟨B, hB⟩ := eventually_atTop.mp (eventually_integral_Ioi_iteratedLog_tail k)
  let N : ℕ := Nat.ceil (max A B)
  have hAN : A ≤ (N : ℝ) := (le_max_left A B).trans (Nat.le_ceil _)
  have hBN : B ≤ (N : ℝ) := (le_max_right A B).trans (Nat.le_ceil _)
  apply AntitoneOn.summable_of_integrableOn_Ioi (N := N)
    (iteratedLogDensity_antitoneOn k (fun x hx => hA x (hAN.trans hx)))
    (hB N hBN).1
  intro x hx
  exact mul_nonneg (sq_nonneg _)
    (Finset.prod_nonneg (fun j hj => (inv_pos.mpr (hA x (hAN.trans hx.le) j
      (Finset.mem_range.mp hj).le)).le))

theorem iteratedLogDensity_div_tail_tendsto (k : ℕ) :
    Tendsto (fun x : ℝ => iteratedLogDensity k x / (iteratedLog k x)⁻¹) atTop (𝓝 0) := by
  have hprod := tendsto_finsetProd (Finset.range k) (fun j _ =>
    tendsto_inv_atTop_zero.comp (iteratedLog_tendsto_atTop j))
  have hmain := (tendsto_inv_atTop_zero.comp (iteratedLog_tendsto_atTop k)).mul hprod
  simp only [zero_mul] at hmain
  apply hmain.congr'
  filter_upwards [iteratedLog_eventually_pos k] with x hx
  simp only [Function.comp_def]
  dsimp only [iteratedLogDensity]
  field_simp [hx.ne']

end CriticalTrees.Cauchy
