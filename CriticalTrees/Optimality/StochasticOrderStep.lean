module

public import CriticalTrees.Optimality.StochasticOrderForcedHeight
public import CriticalTrees.Optimality.StochasticOrderCounting
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # The single-step height stochastic order -/

@[expose] public section

namespace CriticalTrees.Optimality

theorem count_cross_of_ratio_le {a b x y : ℕ} (hx : x ≤ a) (hy : y ≤ b)
    (h : (x : ℝ) / a ≤ (y : ℝ) / b) : x * b ≤ y * a := by
  by_cases ha : a = 0
  · have hx0 : x = 0 := by omega
    simp [ha, hx0]
  by_cases hb : b = 0
  · have hy0 : y = 0 := by omega
    simp [hb, hy0]
  have hapos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  exact_mod_cast (div_le_div_iff₀ hapos hbpos).mp h

theorem skewStep_heightCDF_nat {n : ℕ} {E D : Fin n → ℕ} (h : SkewStep E D) (x : ℕ) :
    (((Law.degreeFinset E).filter (fun U => U.height ≤ x)).card : ℝ) /
        (Law.degreeFinset E).card ≤
      (((Law.degreeFinset D).filter (fun U => U.height ≤ x)).card : ℝ) /
        (Law.degreeFinset D).card := by
  classical
  obtain ⟨i, j, hij, hijdeg, hm, hDi, hDj, hDother⟩ := h
  let classes := (Law.degreeFinset E ∪ Law.degreeFinset D).image (fun U => cutClassKey U i j)
  have data : ∀ z ∈ classes, ∃ T : LabeledTree n,
      cutClassKey T i j = z ∧ E i + E j = (cutSet T i j).card ∧
      ∀ k, k ≠ i → k ≠ j → E k = T.degree k := by
    intro z hz
    obtain ⟨T, hT, hTz⟩ := Finset.mem_image.mp hz
    have hdeg : T.degree = E ∨ T.degree = D := by
      rcases Finset.mem_union.mp hT with hT | hT
      · exact Or.inl (by simpa only [Law.degreeFinset, Finset.mem_filter, Finset.mem_univ, true_and] using hT)
      · exact Or.inr (by simpa only [Law.degreeFinset, Finset.mem_filter, Finset.mem_univ, true_and] using hT)
    refine ⟨T, hTz, ?_, ?_⟩
    · rw [cutSet_card T hij]
      rcases hdeg with hdeg | hdeg
      · rw [hdeg]
      · rw [hdeg, hDi, hDj]
        omega
    · intro k hki hkj
      rcases hdeg with hdeg | hdeg
      · rw [hdeg]
      · rw [hdeg, hDother k hki hkj]
  apply finite_partition_cdf_le (Law.degreeFinset E) (Law.degreeFinset D)
    (fun U => U.height ≤ x) (fun U => cutClassKey U i j) classes
    (fun U hU => Finset.mem_image.mpr ⟨U, Finset.mem_union_left _ hU, rfl⟩)
    (fun U hU => Finset.mem_image.mpr ⟨U, Finset.mem_union_right _ hU, rfl⟩)
    (p := E j) (q := E i + 1) hm (by omega)
  · intro z hz
    obtain ⟨T, hTz, hsum, hother⟩ := data z hz
    rw [← hTz]
    exact class_count_skew_step T hij E D hm hDi hDj hDother hsum hother
  · intro z hz
    obtain ⟨T, hTz, hsum, hother⟩ := data z hz
    rw [← hTz]
    apply count_cross_of_ratio_le
    · rw [Finset.filter_comm]
      exact Finset.card_filter_le _ _
    · rw [Finset.filter_comm]
      exact Finset.card_filter_le _ _
    · exact class_height_step T hij E D hijdeg hm hDi hDj hDother hsum hother x

/-- A single transfer toward the larger degree stochastically decreases height.
The totalized CDF also makes this true for invalid degree vectors. -/
theorem skewStep_degreeHeightCDF {n : ℕ} {E D : Fin n → ℕ} (h : SkewStep E D) (t : ℝ) :
    degreeHeightCDF E t ≤ degreeHeightCDF D t := by
  classical
  by_cases ht : 0 ≤ t
  · simpa only [degreeHeightCDF, ← Nat.le_floor_iff ht] using skewStep_heightCDF_nat h (Nat.floor t)
  · have hnone (U : LabeledTree n) : ¬ (U.height : ℝ) ≤ t := by
      have hpos : (0 : ℝ) ≤ U.height := Nat.cast_nonneg _
      linarith
    simp [degreeHeightCDF, hnone]

end CriticalTrees.Optimality
