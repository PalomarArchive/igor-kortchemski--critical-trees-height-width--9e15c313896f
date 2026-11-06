module

public import CriticalTrees.Optimality.PrintedRouteHubTreesFibres
public import CriticalTrees.Optimality.PrintedRouteHubTreesTail

/-! # Actual degree-uniform height tails for hub trees

The constant size-fibre count transports the weak-composition bounds to the
actual finite set of labelled trees, including all empty-tail cases.
-/

@[expose] public section

open scoped BigOperators

namespace CriticalTrees.Optimality

/-- Any height event has exactly the path-model count times `m!`. -/
theorem card_hub_height_filter {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (hΔ : 1 ≤ Δ)
    (p : ℕ → Prop) [DecidablePred p] :
    ((Law.degreeFinset d).filter fun T => p T.height).card =
      (n - Δ - 1).factorial *
        (Finset.univ.filter fun k : WeakComposition (Δ + 1) (n - Δ - 1) =>
          p (weakCompositionPathHeight k)).card := by
  classical
  have hf (k : WeakComposition (Δ + 1) (n - Δ - 1)) :
      (((Law.degreeFinset d).filter fun T => p T.height).filter
        fun T => pathSizes hd T = k.val).card =
      if p (weakCompositionPathHeight k) then (n - Δ - 1).factorial else 0 := by
    by_cases hp : p (weakCompositionPathHeight k)
    · have he : (((Law.degreeFinset d).filter fun T => p T.height).filter
          fun T => pathSizes hd T = k.val) =
          (Law.degreeFinset d).filter (fun T => pathSizes hd T = k.val) := by
        ext T
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hT, _⟩, hk⟩
          exact ⟨hT, hk⟩
        · rintro ⟨hT, hk⟩
          refine ⟨⟨hT, ?_⟩, hk⟩
          rwa [height_eq_of_pathSizes_eq hd hΔ T hT k hk]
      rw [he, ite_eq_left hp, card_pathSizes_fiber hd hΔ k]
    · have he : (((Law.degreeFinset d).filter fun T => p T.height).filter
          fun T => pathSizes hd T = k.val) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro T hT
        obtain ⟨hT, hk⟩ := Finset.mem_filter.mp hT
        obtain ⟨hT, hpT⟩ := Finset.mem_filter.mp hT
        rw [height_eq_of_pathSizes_eq hd hΔ T hT k hk] at hpT
        exact hp hpT
      rw [he, Finset.card_empty, ite_eq_right hp]
  calc
    _ = ∑ k : WeakComposition (Δ + 1) (n - Δ - 1),
        (((Law.degreeFinset d).filter fun T => p T.height).filter
          fun T => pathSizes hd T = k.val).card :=
      card_hub_subset_eq_sum_fibres hd hΔ _ (Finset.filter_subset _ _)
    _ = ∑ k : WeakComposition (Δ + 1) (n - Δ - 1),
        if p (weakCompositionPathHeight k) then (n - Δ - 1).factorial else 0 := by
      exact Finset.sum_congr rfl (fun k _ => hf k)
    _ = _ := by rw [← Finset.sum_filter]; simp [Nat.mul_comm]

/-- Exact finite-law transport, without any probability-space assumptions. -/
theorem hub_height_ratio_eq_weakComposition {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (hΔ : 1 ≤ Δ)
    (p : ℕ → Prop) [DecidablePred p] :
    ((((Law.degreeFinset d).filter fun T => p T.height).card : ℕ) : ℝ) /
        ((Law.degreeFinset d).card : ℝ) =
      (((Finset.univ.filter fun k : WeakComposition (Δ + 1) (n - Δ - 1) =>
        p (weakCompositionPathHeight k)).card : ℕ) : ℝ) /
          (((n - Δ - 1 + Δ).choose Δ : ℕ) : ℝ) := by
  classical
  rw [card_hub_height_filter hd hΔ, card_hub_degreeFinset hd, card_weakComposition]
  push_cast
  exact mul_div_mul_left _ _ (by
    exact_mod_cast (Nat.factorial_ne_zero (n - Δ - 1)))

/-- The existing degree-height CDF is exactly the composition-model CDF. -/
theorem degreeHeightCDF_hub_eq {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (hΔ : 1 ≤ Δ) (t : ℝ) :
    degreeHeightCDF d t =
      (((Finset.univ.filter fun k : WeakComposition (Δ + 1) (n - Δ - 1) =>
        (weakCompositionPathHeight k : ℝ) ≤ t).card : ℕ) : ℝ) /
          (((n - Δ - 1 + Δ).choose Δ : ℕ) : ℝ) := by
  exact hub_height_ratio_eq_weakComposition hd hΔ (fun z => (z : ℝ) ≤ t)

/-- The actual hub-tree height tail, for every natural `s`. -/
theorem hub_height_tail_measure {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (hΔ : 1 ≤ Δ) (s : ℕ) :
    ((((Law.degreeFinset d).filter fun T => 2 * s + 1 < T.height).card : ℕ) : ℝ) /
        ((Law.degreeFinset d).card : ℝ) ≤
      (Δ + 1 : ℝ) * (1 - (Δ : ℝ) / (n : ℝ)) ^ s := by
  classical
  rw [hub_height_ratio_eq_weakComposition hd hΔ (fun t => 2 * s + 1 < t)]
  have hb := weakComposition_height_tail_measure_all (n - Δ - 1) Δ s
  have hn := hd.delta_lt
  have hnreal : (((n - Δ - 1 : ℕ) : ℝ) + Δ + 1) = n := by
    exact_mod_cast (show n - Δ - 1 + Δ + 1 = n by omega)
  rwa [hnreal] at hb

/-- The actual degree-uniform tail at the printed logarithmic threshold.
There is no restriction comparing the ceiling with the unary-label count. -/
theorem hub_height_tail_ceil {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (hΔ : 1 ≤ Δ) :
    ((((Law.degreeFinset d).filter fun T =>
      2 * Nat.ceil (2 * (n : ℝ) * Real.log n / (Δ : ℝ)) + 1 < T.height).card : ℕ) : ℝ) /
        ((Law.degreeFinset d).card : ℝ) ≤
      (Δ + 1 : ℝ) * (n : ℝ) ^ (-2 : ℤ) := by
  have hn := hd.delta_lt
  exact (hub_height_tail_measure hd hΔ _).trans
    (mul_le_mul_of_nonneg_left
      (one_sub_div_pow_ceil_two_mul_log_le (by omega) hΔ (by omega)) (by positivity))

end CriticalTrees.Optimality
