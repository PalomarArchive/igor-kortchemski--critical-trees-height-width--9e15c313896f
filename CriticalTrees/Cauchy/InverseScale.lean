module

public import CriticalTrees.Cauchy.IntegralScale
public import Mathlib.Topology.Order.IntermediateValue

/-! # Range and true inverse identities for the actual survival integral -/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Cauchy

theorem exists_survivalScale_eq (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1)
    {y : ℝ} (hy : 0 ≤ y) : ∃ s ∈ Set.Ioc (0 : ℝ) 1, survivalScale μ s = y := by
  have hb : 0 < (μ 0).toReal := by simpa only [ell_one] using ell_pos μ hm hne zero_lt_one le_rfl
  let s := Real.exp (-(μ 0).toReal * y)
  have hspos : 0 < s := Real.exp_pos _
  have hsone : s ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hlarge : y ≤ survivalScale μ s := by
    have h := survivalScale_log_lower μ hm hne ⟨hspos, hsone⟩
    have heq : -Real.log s / (μ 0).toReal = y := by
      dsimp [s]
      rw [Real.log_exp]
      field_simp
    rwa [heq] at h
  have hcont : ContinuousOn (survivalScale μ) (Set.Icc s 1) :=
    (continuousOn_survivalScale μ hm hne).mono fun x hx => ⟨hspos.trans_le hx.1, hx.2⟩
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc' hsone hcont
    (show y ∈ Set.Icc (survivalScale μ 1) (survivalScale μ s) by
      rw [survivalScale_one]; exact ⟨hy, hlarge⟩)
  exact ⟨x, ⟨hspos.trans_le hx.1, hx.2⟩, hxy⟩

theorem inverseSurvivalScale_mem (μ : PMF ℕ) (y : ℝ) :
    inverseSurvivalScale μ y ∈ Set.Ioc (0 : ℝ) 1 := by
  unfold inverseSurvivalScale
  exact Subtype.property _

theorem survivalScale_inverse (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1)
    {y : ℝ} (hy : 0 ≤ y) : survivalScale μ (inverseSurvivalScale μ y) = y := by
  let : Nonempty (Set.Ioc (0 : ℝ) 1) := ⟨⟨1, zero_lt_one, le_rfl⟩⟩
  obtain ⟨s, hs, heq⟩ := exists_survivalScale_eq μ hm hne hy
  exact Function.invFun_eq (f := fun s : Set.Ioc (0 : ℝ) 1 => survivalScale μ s)
    ⟨⟨s, hs⟩, heq⟩

theorem inverse_survivalScale (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1)
    {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) : inverseSurvivalScale μ (survivalScale μ s) = s := by
  let : Nonempty (Set.Ioc (0 : ℝ) 1) := ⟨⟨1, zero_lt_one, le_rfl⟩⟩
  have hinj : Function.Injective (fun x : Set.Ioc (0 : ℝ) 1 => survivalScale μ x) := by
    intro x y hxy
    apply Subtype.ext
    exact (strictAntiOn_survivalScale μ hm hne).injOn x.property y.property hxy
  exact congrArg Subtype.val (Function.leftInverse_invFun hinj ⟨s, hs⟩)

theorem inverseSurvivalScale_zero (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    inverseSurvivalScale μ 0 = 1 := by
  simpa only [survivalScale_one] using inverse_survivalScale μ hm hne
    (show (1 : ℝ) ∈ Set.Ioc 0 1 from ⟨zero_lt_one, le_rfl⟩)

theorem strictAntiOn_inverseSurvivalScale (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    StrictAntiOn (inverseSurvivalScale μ) (Set.Ici 0) := by
  intro a ha b hb hab
  by_contra h
  have hle := (strictAntiOn_survivalScale μ hm hne).antitoneOn
    (inverseSurvivalScale_mem μ a) (inverseSurvivalScale_mem μ b) (le_of_not_gt h)
  rw [survivalScale_inverse μ hm hne ha, survivalScale_inverse μ hm hne hb] at hle
  exact (not_le_of_gt hab) hle

theorem inverseSurvivalScale_tendsto_zero (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    Tendsto (inverseSurvivalScale μ) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun y => ha.trans (inverseSurvivalScale_mem μ y).1
  · intro b hb
    let s : ℝ := min (b / 2) 1
    have hs : s ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨lt_min (half_pos hb) zero_lt_one, min_le_right _ _⟩
    have hsb : s < b := (min_le_left _ _).trans_lt (by linarith)
    filter_upwards [eventually_ge_atTop (survivalScale μ s)] with y hy
    have hV : 0 ≤ survivalScale μ s := survivalScale_nonneg μ hm hne hs
    have hle := (strictAntiOn_inverseSurvivalScale μ hm hne).antitoneOn hV (hV.trans hy) hy
    rw [inverse_survivalScale μ hm hne hs] at hle
    exact hle.trans_lt hsb

end CriticalTrees.Cauchy
