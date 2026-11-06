module

public import CriticalTrees.Cauchy.LocalCauchy
public import CriticalTrees.Walk.SourceGWRW
public import CriticalTrees.Universal.TreeSize
public import CriticalTrees.Law.CriticalRealMean

/-!
# Equality of the lexicographic and breadth-first exploration laws under size conditioning
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CriticalTrees.Cauchy

/-- Size-conditioned event as a path event: for any exploration path `f` of length
`size + 1`, the conditioned law of `{f t ∈ A}` is a ratio of path-law masses. -/
private theorem sizeLaw_path_eq (μ : PMF ℕ) (n : ℕ) (f : PlaneTree → List ℤ)
    (hf : ∀ t, (f t).length = t.size + 1) (A : Set (List ℤ)) :
    Law.sizeLaw μ n {t : PlaneTree | f t ∈ A} =
      (LocallyFinite.bienaymeLaw μ.toMeasure
          (PlaneTree.toLocallyFinite '' {t : PlaneTree | f t ∈ {p | p.length = n + 1}}))⁻¹ *
        LocallyFinite.bienaymeLaw μ.toMeasure
          (PlaneTree.toLocallyFinite '' {t : PlaneTree | f t ∈ A ∩ {p | p.length = n + 1}}) := by
  rw [Universal.sizeLaw_event_eq_cond_image, cond_apply (LocallyFinite.measurableSet_sizeEvent n)]
  have h1 : LocallyFinite.sizeEvent n =
      PlaneTree.toLocallyFinite '' {t : PlaneTree | f t ∈ {p | p.length = n + 1}} := by
    rw [LocallyFinite.sizeEvent_eq_image]
    congr 1
    ext t
    simp [hf t]
  rw [← h1]
  congr 2
  rw [h1, ← Set.image_inter PlaneTree.toLocallyFinite_injective]
  congr 1
  ext t
  simp [and_comm]

theorem sizeLaw_dfsPath_eq_bfsPath (μ : PMF ℕ)
    (hm : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure) ≤ 1) (h0 : μ 0 ≠ 0) (n : ℕ) (A : Set (List ℤ)) :
    Law.sizeLaw μ n {t : PlaneTree | t.dfsPath ∈ A} = Law.sizeLaw μ n {t : PlaneTree | t.bfsPath ∈ A} := by
  obtain ⟨hd, hb, -⟩ := source_GWRW μ hm h0
  rw [sizeLaw_path_eq μ n _ PlaneTree.length_dfsPath, sizeLaw_path_eq μ n _ PlaneTree.length_bfsPath,
    ← hd, ← hd, ← hb, ← hb]

theorem sizeLaw_dfsPath_eq_bfsPath_of_localCauchy (μ : PMF ℕ) (hμ : IsLocalCauchy μ) (n : ℕ)
    (A : Set (List ℤ)) :
    Law.sizeLaw μ n {t : PlaneTree | t.dfsPath ∈ A} = Law.sizeLaw μ n {t : PlaneTree | t.bfsPath ∈ A} :=
  sizeLaw_dfsPath_eq_bfsPath μ (Law.lintegral_natCast_eq_one_of_critical μ hμ.1).le
    (Law.zero_atom_ne_zero_of_critical hμ.1 hμ.nonunary) n A

end CriticalTrees.Cauchy
