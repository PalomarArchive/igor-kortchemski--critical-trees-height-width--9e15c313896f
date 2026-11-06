module

public import CriticalTrees.Cauchy.LocalBridgeRetainedExpectation
public import CriticalTrees.Cauchy.LocalBridgePotter
public import CriticalTrees.Cauchy.LocalBridgeUniform
import Mathlib.Tactic

/-! # The local one-big-jump bridge estimate

Blueprint Lemmas 4–5, with the prescribed centering and increment mass
`p(k) = μ(k+1)`. The lower counting estimate uses disjoint marks with every
retained increment below the cutoff; the upper estimate uses the union bound.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace CriticalTrees.Cauchy

/-- Uniform local regularity along the bridge centering. -/
theorem bridge_mass_ratio_uniform (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {η ε : ℝ}
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, |(k : ℝ) / centering μ a n - 1| ≤ η →
      |(μ (k + 1)).toReal / (μ (⌈centering μ a n⌉₊ + 1)).toReal - 1| ≤ 16 * η + ε :=
  (centering_tendsto_atTop μ hμ ha (ha.tendsto_atTop hμ)).eventually
    (step_mass_ratio_uniform μ hμ hη hηhalf hε)

/-- Uniform domination over every increment above a fixed fraction of the
bridge centering. -/
theorem bridge_mass_ratio_bounded (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, δ * centering μ a n < k →
      (μ (k + 1)).toReal / (μ (⌈centering μ a n⌉₊ + 1)).toReal ≤ C := by
  obtain ⟨C, hC, hbound⟩ := step_mass_ratio_bounded μ hμ hδ
  exact ⟨C, hC, (centering_tendsto_atTop μ hμ ha (ha.tendsto_atTop hμ)).eventually hbound⟩

/-- The normalizing atom is eventually strictly positive. -/
theorem bridge_reference_mass_pos (μ : PMF ℕ) (hμ : IsLocalCauchy μ)
    {a : ℕ → ℝ} (ha : IsStepQuantile μ a) :
    ∀ᶠ n : ℕ in atTop, 0 < (μ (⌈centering μ a n⌉₊ + 1)).toReal := by
  have hbt := centering_tendsto_atTop μ hμ ha (ha.tendsto_atTop hμ)
  have hk : Tendsto (fun n => ⌈centering μ a n⌉₊ + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ _) (tendsto_nat_ceil_atTop.comp hbt)
  filter_upwards [hk.eventually hμ.eventually_support] with n hn
  exact ENNReal.toReal_pos hn (μ.apply_ne_top _)

/-- Blueprint Lemma 5's one-big-jump half: at least one increment exceeds
`b_n/64`. -/
theorem bridge_one_big_jump (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) :
    Tendsto (fun n : ℕ =>
      ((Measure.pi fun _ : Fin n => μ.toMeasure)
        (largeBridgeEvent n (centering μ a n / 64))).toReal /
          ((n : ℝ) * (μ (⌈centering μ a n⌉₊ + 1)).toReal)) atTop (𝓝 1) := by
  have hlo := retained_completion_weight_integral_tendsto μ hμ ha
  have hhi := completion_weight_integral_tendsto μ hμ ha
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [bridge_reference_mass_pos μ hμ ha, eventually_gt_atTop (0 : ℕ)]
      with n hpn hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have he : n - 1 + 1 = n := by omega
    have h := unique_large_marked_le_probability μ (n - 1) (centering μ a n / 64)
    rw [he] at h
    have hh := div_le_div_of_nonneg_right h (mul_nonneg hnR.le hpn.le)
    convert hh using 1
    field_simp
  · filter_upwards [bridge_reference_mass_pos μ hμ ha, eventually_gt_atTop (0 : ℕ)]
      with n hpn hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have he : n - 1 + 1 = n := by omega
    have h := large_bridge_probability_le_marked μ (n - 1) (centering μ a n / 64)
    rw [he] at h
    have hh := div_le_div_of_nonneg_right h (mul_nonneg hnR.le hpn.le)
    convert hh using 1
    field_simp

/-- Exact disjoint decomposition according to the presence of a large increment. -/
theorem bridge_probability_split (μ : PMF ℕ) (n : ℕ) (y : ℝ) :
    ((Measure.pi fun _ : Fin n => μ.toMeasure) (countBridges n)).toReal =
      ((Measure.pi fun _ : Fin n => μ.toMeasure) (noLargeBridgeEvent n y)).toReal +
      ((Measure.pi fun _ : Fin n => μ.toMeasure) (largeBridgeEvent n y)).toReal := by
  have heq : countBridges n = noLargeBridgeEvent n y ∪ largeBridgeEvent n y := by
    ext ω
    simp only [noLargeBridgeEvent, largeBridgeEvent, mem_inter_iff, mem_union,
      mem_ofPred_eq]
    constructor
    · intro h
      by_cases hh : ∀ i, (ω i : ℝ) - 1 ≤ y
      · exact Or.inl ⟨h, hh⟩
      · exact Or.inr ⟨h, by simpa only [not_forall, not_le] using hh⟩
    · rintro (h | h) <;> exact h.1
  have hd : Disjoint (noLargeBridgeEvent n y) (largeBridgeEvent n y) := by
    apply Set.disjoint_left.mpr
    intro ω h1 h2
    obtain ⟨i, hi⟩ := h2.2
    exact (not_lt_of_ge (h1.2 i)) hi
  rw [heq, measure_union hd (Set.to_countable _).measurableSet,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

/-- The local one-big-jump estimate `P(S_n = -1) ~ n p(ceil b_n)`. -/
theorem bridge_local_asymptotic (μ : PMF ℕ) (hμ : IsLocalCauchy μ) {a : ℕ → ℝ}
    (ha : IsStepQuantile μ a) :
    Tendsto (fun n : ℕ =>
      ((Measure.pi fun _ : Fin n => μ.toMeasure) (countBridges n)).toReal /
        ((n : ℝ) * (μ (⌈centering μ a n⌉₊ + 1)).toReal)) atTop (𝓝 1) := by
  have h := (bridge_no_large_jump μ hμ ha).add (bridge_one_big_jump μ hμ ha)
  simp only [zero_add] at h
  convert h using 1
  funext n
  rw [bridge_probability_split μ n (centering μ a n / 64), add_div]

end CriticalTrees.Cauchy
