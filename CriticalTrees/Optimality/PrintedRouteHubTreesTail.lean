module

public import CriticalTrees.Optimality.PrintedRouteHubTreesGeometry

/-! # Empty-tail cases and unrestricted path-model bounds

The actual-tree tail is proved here in its empty-event range. The complete
transport using constant-cardinality size fibres is in `PrintedRouteHubTreesLaw`.
-/

@[expose] public section

open scoped BigOperators

namespace CriticalTrees.Optimality

theorem weakCompositionPathHeight_le {m Δ : ℕ} (k : WeakComposition (Δ + 1) m) :
    weakCompositionPathHeight k ≤ m + 1 := by
  classical
  have hsum := Finset.sum_erase_add (Finset.univ : Finset (Fin (Δ + 1))) k.val
    (Finset.mem_univ 0)
  rw [k.property] at hsum
  have hsup : (Finset.univ.erase (0 : Fin (Δ + 1))).sup k.val ≤
      ∑ i ∈ Finset.univ.erase (0 : Fin (Δ + 1)), k.val i := by
    apply Finset.sup_le
    intro i hi
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (k.val j)) hi
  dsimp [weakCompositionPathHeight]
  omega

/-- The weak-composition event is empty once `s` exceeds its total mass. -/
theorem weakComposition_height_tail_eq_empty (m Δ s : ℕ) (hs : m ≤ 2 * s) :
    (Finset.univ.filter fun k : WeakComposition (Δ + 1) m =>
      2 * s + 1 < weakCompositionPathHeight k) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  have hb := weakCompositionPathHeight_le k
  have hh := (Finset.mem_filter.mp hk).2
  omega

/-- The merged stars-and-bars tail bound, now including every natural `s`. -/
theorem weakComposition_height_tail_measure_all (m Δ s : ℕ) :
    (((Finset.univ.filter fun k : WeakComposition (Δ + 1) m =>
      2 * s + 1 < weakCompositionPathHeight k).card : ℕ) : ℝ) /
        ((m + Δ).choose Δ : ℝ) ≤
      (Δ + 1 : ℝ) * (1 - (Δ : ℝ) / ((m : ℝ) + Δ + 1)) ^ s := by
  classical
  by_cases hs : s ≤ m
  · exact weakComposition_height_tail_measure m Δ s hs
  · rw [weakComposition_height_tail_eq_empty m Δ s (by omega)]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div]
    have hb : 0 ≤ 1 - (Δ : ℝ) / ((m : ℝ) + Δ + 1) := by
      apply sub_nonneg.mpr
      rw [div_le_one (by positivity : (0 : ℝ) < (m : ℝ) + Δ + 1)]
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    exact mul_nonneg (by positivity) (pow_nonneg hb s)

/-- The logarithmic path-model specialization has no restriction on its
ceiling relative to `m`. -/
theorem weakComposition_height_tail_ceil_all (n m Δ : ℕ)
    (hn : 2 ≤ n) (hΔ : 1 ≤ Δ) (hΔn : Δ ≤ n) (hnm : n = m + Δ + 1) :
    (((Finset.univ.filter fun k : WeakComposition (Δ + 1) m =>
      2 * Nat.ceil (2 * (n : ℝ) * Real.log n / (Δ : ℝ)) + 1 <
        weakCompositionPathHeight k).card : ℕ) : ℝ) /
        ((m + Δ).choose Δ : ℝ) ≤
      (Δ + 1 : ℝ) * (n : ℝ) ^ (-2 : ℤ) := by
  have hbound := weakComposition_height_tail_measure_all m Δ
    (Nat.ceil (2 * (n : ℝ) * Real.log n / (Δ : ℝ)))
  have hnreal : (n : ℝ) = (m : ℝ) + Δ + 1 := by exact_mod_cast hnm
  rw [← hnreal] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (one_sub_div_pow_ceil_two_mul_log_le hn hΔ hΔn) (by positivity))

/-- A hub tree's height is bounded by the number of unary labels plus one. -/
theorem hub_height_le {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (hΔ : 1 ≤ Δ)
    (T : LabeledTree n) (hT : T ∈ Law.degreeFinset d) :
    T.height ≤ n - Δ - 1 + 1 := by
  have hb := weakCompositionPathHeight_le (hubTreeComposition hd hΔ ⟨T, hT⟩)
  have he := height_eq_pathSizes hd hΔ T hT
  exact he.le.trans hb

/-- The actual degree-uniform tail event is empty throughout the terminal
range, in particular whenever `s > m`. -/
theorem hub_height_tail_eq_empty {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (hΔ : 1 ≤ Δ) (s : ℕ)
    (hs : n - Δ - 1 ≤ 2 * s) :
    ((Law.degreeFinset d).filter fun T => 2 * s + 1 < T.height) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro T hT
  obtain ⟨hT, hh⟩ := Finset.mem_filter.mp hT
  have hb := hub_height_le hd hΔ T hT
  omega

theorem hub_height_tail_ratio_eq_zero {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (hΔ : 1 ≤ Δ) (s : ℕ)
    (hs : n - Δ - 1 ≤ 2 * s) :
    ((((Law.degreeFinset d).filter fun T => 2 * s + 1 < T.height).card : ℕ) : ℝ) /
      ((Law.degreeFinset d).card : ℝ) = 0 := by
  rw [hub_height_tail_eq_empty hd hΔ s hs]
  simp

end CriticalTrees.Optimality
