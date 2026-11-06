module

public import CriticalTrees.Cauchy.SurvivalDefinitions
public import CriticalTrees.LocallyFinite.Normalization
public import CriticalTrees.Tree.Geometry

/-! # Finite-tree height and actual survival probabilities

The positive-address embedding preserves depth. Under a non-unary critical
law, almost-sure finiteness then identifies survival with the height tail of
the actual finite-plane-tree offspring weights.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CriticalTrees.Cauchy

/-- The root has height zero, so extinction by generation `n` means height `< n`.
The statement includes `n=0`, where neither side holds. -/
theorem toLocallyFinite_mem_extinctBy_iff (t : PlaneTree) (n : ℕ) :
    t.toLocallyFinite ∈ LocallyFinite.extinctBy n ↔ t.height < n := by
  change (∀ u, LocallyFinite.Present t.toLocallyFinite u → u.length < n) ↔ _
  constructor
  · intro h
    have hn : 0 < n := h [] (LocallyFinite.present_nil _)
    rw [PlaneTree.height, Finset.sup_lt_iff hn]
    intro u hu
    have hv := (PlaneTree.mem_vertices_iff t u).mp (List.mem_toFinset.mp hu)
    have hp := (PlaneTree.present_toLocallyFinite t u).mpr hv
    simpa only [PlaneTree.positiveAddress, List.length_map] using h _ hp
  · intro hh u hu
    obtain ⟨v, rfl⟩ := PlaneTree.exists_positiveAddress_of_present hu
    have hv := (PlaneTree.present_toLocallyFinite t v).mp hu
    have hl := PlaneTree.length_le_height ((PlaneTree.mem_vertices_iff t v).mpr hv)
    simpa only [PlaneTree.positiveAddress, List.length_map] using hl.trans_lt hh

/-- The actual finite-part measure gives the height tail whenever it has full
mass; the critical specialization below proves this premise. -/
theorem bienaymeLaw_height_tail_eq_tsum_of_ae_finite (μ : PMF ℕ)
    (hfinite : ∀ᵐ T ∂LocallyFinite.bienaymeLaw μ.toMeasure,
      LocallyFinite.FiniteVertices T) (n : ℕ) :
    LocallyFinite.bienaymeLaw μ.toMeasure (LocallyFinite.extinctBy n)ᶜ =
      ∑' t : PlaneTree, if n ≤ t.height then t.weight μ else 0 := by
  classical
  have hrestrict : (LocallyFinite.bienaymeLaw μ.toMeasure).restrict
      {T : LocallyFinite.Tree | LocallyFinite.FiniteVertices T} =
      LocallyFinite.bienaymeLaw μ.toMeasure := Measure.restrict_eq_self_of_ae_mem hfinite
  have hsum := LocallyFinite.bienaymeLaw_restrict_finiteVertices μ.toMeasure
  rw [hrestrict] at hsum
  have hA := (LocallyFinite.measurableSet_extinctBy n).compl
  rw [hsum, Measure.sum_apply _ hA]
  apply tsum_congr
  intro t
  rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
  by_cases ht : n ≤ t.height
  · simp [Set.indicator, toLocallyFinite_mem_extinctBy_iff, ht, PMF.toMeasure_apply_singleton]
  · simp [Set.indicator, toLocallyFinite_mem_extinctBy_iff, ht]

/-- Under the source's non-unary critical assumption, survival is exactly the
real sum of offspring-product weights of all finite trees of height at least `n`.
No size conditioning or auxiliary tree law is substituted. -/
theorem survival_eq_tsum_height_of_critical (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (hne : μ 1 ≠ 1) (n : ℕ) :
    survival μ n = ∑' t : PlaneTree,
      if n ≤ t.height then (t.weight μ).toReal else 0 := by
  classical
  have hmean : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure ≤ 1 := by
    rw [lintegral_countable']
    simpa [PMF.toMeasure_apply_singleton] using hm.le
  have hne' : μ.toMeasure {1} ≠ 1 := by
    simpa [PMF.toMeasure_apply_singleton] using hne
  have hfinite := LocallyFinite.ae_finiteVertices_bienaymeLaw μ.toMeasure hmean hne'
  have hwt (t : PlaneTree) : t.weight μ ≠ ∞ := by
    have h := measure_ne_top (LocallyFinite.bienaymeLaw μ.toMeasure) {t.toLocallyFinite}
    rw [LocallyFinite.bienaymeLaw_toLocallyFinite] at h
    simpa [PMF.toMeasure_apply_singleton] using h
  unfold survival
  rw [bienaymeLaw_height_tail_eq_tsum_of_ae_finite μ hfinite n,
    ENNReal.tsum_toReal_eq (fun t => by split_ifs <;> simp_all)]
  apply tsum_congr
  intro t
  split_ifs <;> rfl

end CriticalTrees.Cauchy
