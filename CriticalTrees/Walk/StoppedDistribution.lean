module

public import CriticalTrees.Walk.StoppedCylinder

/-!
# The actual stopped iid walk has the Bienaymé exploration law

The disjoint iid tree cylinders have total probability one by the independently
constructed branching/extinction normalization. Thus the no-hit sentinel is
null. Both DFS and BFS laws are identified on every finite-word event.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal
namespace CriticalTrees.Walk

/-- The excursion cylinders cover almost every iid sequence in the mean-at-most-one case. -/
theorem treeCylinder_iUnion_mass (μ : PMF ℕ)
    (hm : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure) ≤ 1) (hne : μ 1 ≠ 1) :
    sequenceLaw μ (⋃ t : PlaneTree, treeCylinder t) = 1 := by
  rw [measure_iUnion pairwise_disjoint_treeCylinder measurableSet_treeCylinder]
  simp_rw [treeCylinder_mass]
  have hne' : μ.toMeasure {1} ≠ 1 := by
    simpa [PMF.toMeasure_apply_singleton] using hne
  have h := LocallyFinite.tsum_weight_eq_one μ.toMeasure hm hne'
  simpa [PMF.toMeasure_apply_singleton] using h

/-- Almost every actual iid sequence realizes one finite tree cylinder. -/
theorem ae_mem_treeCylinder (μ : PMF ℕ)
    (hm : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure) ≤ 1) (hne : μ 1 ≠ 1) :
    ∀ᵐ ω ∂sequenceLaw μ, ∃ t : PlaneTree, ω ∈ treeCylinder t := by
  have hmeas : MeasurableSet (⋃ t : PlaneTree, treeCylinder t) :=
    MeasurableSet.iUnion measurableSet_treeCylinder
  have hnull : sequenceLaw μ (⋃ t : PlaneTree, treeCylinder t)ᶜ = 0 := by
    rw [measure_compl hmeas (measure_ne_top _ _), treeCylinder_iUnion_mass μ hm hne,
      measure_univ, tsub_self]
  apply ae_iff.mpr
  have hs : {ω | ¬ ∃ t : PlaneTree, ω ∈ treeCylinder t} =
      (⋃ t : PlaneTree, treeCylinder t)ᶜ := by
    ext ω
    simp
  rw [hs]
  exact hnull

/-- The actual iid walk reaches its first excursion endpoint almost surely. -/
theorem ae_hits (μ : PMF ℕ)
    (hm : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure) ≤ 1) (hne : μ 1 ≠ 1) :
    ∀ᵐ ω ∂sequenceLaw μ, ∃ n, ω ∈ hitEvent n := by
  filter_upwards [ae_mem_treeCylinder μ hm hne] with ω hω
  obtain ⟨t, ht⟩ := hω
  exact ⟨t.size, mem_hitEvent_of_mem_treeCylinder ht⟩

/-- The empty no-hit branch has probability zero under the source normalization hypotheses. -/
theorem no_hit_mass_zero (μ : PMF ℕ)
    (hm : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure) ≤ 1) (hne : μ 1 ≠ 1) :
    sequenceLaw μ {ω | ¬ ∃ n, ω ∈ hitEvent n} = 0 :=
  ae_iff.mp (ae_hits μ hm hne)

/-- The stopped-word event distribution from the actual infinite iid probability space. -/
theorem firstPassageWord_mass_eq_tsum_tree (μ : PMF ℕ)
    (hm : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure) ≤ 1) (hne : μ 1 ≠ 1)
    (A : Set (List ℤ)) :
    sequenceLaw μ {ω | firstPassageWord ω ∈ A} =
      ∑' t : PlaneTree, Set.indicator {t | t.increments ∈ A} (PlaneTree.weight μ) t := by
  classical
  let E : PlaneTree → Set SampleSpace :=
    fun t => if t.increments ∈ A then treeCylinder t else ∅
  have hsub (t : PlaneTree) : E t ⊆ treeCylinder t := by
    dsimp [E]
    split_ifs <;> simp
  have hmeas (t : PlaneTree) : MeasurableSet (E t) := by
    dsimp [E]
    split_ifs
    · exact measurableSet_treeCylinder t
    · exact MeasurableSet.empty
  have hdisj : Pairwise (Function.onFun Disjoint E) :=
    fun s t hst => (pairwise_disjoint_treeCylinder hst).mono (hsub s) (hsub t)
  have hae : {ω | firstPassageWord ω ∈ A} =ᵐ[sequenceLaw μ] ⋃ t, E t := by
    filter_upwards [ae_mem_treeCylinder μ hm hne] with ω hω
    obtain ⟨t, ht⟩ := hω
    have hword : firstPassageWord ω = t.increments := by
      change ω ∈ {ω | firstPassageWord ω = t.increments}
      rw [firstPassageWord_eq_increments]
      exact ht
    apply propext
    constructor
    · intro ha
      apply Set.mem_iUnion.mpr
      refine ⟨t, ?_⟩
      have hta : t.increments ∈ A := by rwa [hword] at ha
      simpa [E, hta] using ht
    · intro hu
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hu
      have hsa : s.increments ∈ A := by
        by_contra hsa
        simp [E, hsa] at hs
      have hcs := hsub s hs
      have hws : firstPassageWord ω = s.increments := by
        change ω ∈ {ω | firstPassageWord ω = s.increments}
        rw [firstPassageWord_eq_increments]
        exact hcs
      rwa [hws]
  calc
    sequenceLaw μ {ω | firstPassageWord ω ∈ A} = sequenceLaw μ (⋃ t, E t) :=
      measure_congr hae
    _ = ∑' t : PlaneTree, sequenceLaw μ (E t) := measure_iUnion hdisj hmeas
    _ = _ := by
      apply tsum_congr
      intro t
      by_cases ht : t.increments ∈ A <;>
        simp [E, ht, treeCylinder_mass, Set.indicator]

/-- Any code event of the constructed tree law is the sum of its genuine finite atoms. -/
theorem bienayme_code_image_mass (μ : PMF ℕ) (code : PlaneTree → List ℤ)
    (A : Set (List ℤ)) :
    LocallyFinite.bienaymeLaw μ.toMeasure
        (PlaneTree.toLocallyFinite '' {t : PlaneTree | code t ∈ A}) =
      ∑' t : PlaneTree, Set.indicator {t | code t ∈ A} (PlaneTree.weight μ) t := by
  classical
  let B := PlaneTree.toLocallyFinite '' {t : PlaneTree | code t ∈ A}
  have hB : MeasurableSet B := (Set.to_countable _).image _ |>.measurableSet
  have hsub : B ⊆ {T | LocallyFinite.FiniteVertices T} := by
    rintro T ⟨t, _, rfl⟩
    exact t.finiteVertices_toLocallyFinite
  have hrestrict : (LocallyFinite.bienaymeLaw μ.toMeasure).restrict
      {T | LocallyFinite.FiniteVertices T} B =
      LocallyFinite.bienaymeLaw μ.toMeasure B := by
    rw [Measure.restrict_apply hB, Set.inter_eq_left.mpr hsub]
  change LocallyFinite.bienaymeLaw μ.toMeasure B = _
  rw [← hrestrict, LocallyFinite.bienaymeLaw_restrict_finiteVertices,
    Measure.sum_apply _ hB]
  apply tsum_congr
  intro t
  have hmem : t.toLocallyFinite ∈ B ↔ code t ∈ A := by
    constructor
    · rintro ⟨s, hs, hst⟩
      have heq := PlaneTree.toLocallyFinite_injective hst
      simpa [heq] using hs
    · intro ht
      exact ⟨t, ht, rfl⟩
  rw [Measure.smul_apply, Measure.dirac_apply' _ hB, smul_eq_mul]
  by_cases ht : code t ∈ A <;>
    simp [Set.indicator, hmem, ht, PMF.toMeasure_apply_singleton]

/-- DFS codes transport degree-product weights to all excursion-word events. -/
theorem tsum_weight_dfs_event (p : ℕ → ℝ≥0∞) (A : Set (List ℤ)) :
    (∑' t : PlaneTree, Set.indicator {t | t.increments ∈ A} (PlaneTree.weight p) t) =
      ∑' xs : List ℤ,
        Set.indicator {xs | IsTreeExcursion xs ∧ xs ∈ A} (walkWeight p) xs := by
  classical
  have hrange : Function.support
      (Set.indicator {xs | IsTreeExcursion xs ∧ xs ∈ A} (walkWeight p)) ⊆
        Set.range PlaneTree.increments := by
    intro xs hx
    by_contra hr
    apply hx
    have hx' : xs ∉ {xs | IsTreeExcursion xs ∧ xs ∈ A} := fun h =>
      hr (by
        obtain ⟨t, ht, _⟩ := (PlaneTree.isTreeExcursion_iff_existsUnique xs).mp h.1
        exact ⟨t, ht⟩)
    exact Set.indicator_of_notMem hx' _
  rw [← PlaneTree.increments_injective.tsum_eq hrange]
  refine tsum_congr fun t => ?_
  by_cases ht : t.increments ∈ A
  · rw [Set.indicator_of_mem (show t ∈ {t | t.increments ∈ A} from ht),
      Set.indicator_of_mem (show t.increments ∈ {xs | IsTreeExcursion xs ∧ xs ∈ A}
        from ⟨PlaneTree.isTreeExcursion_increments t, ht⟩), PlaneTree.walkWeight_increments]
  · rw [Set.indicator_of_notMem (show t ∉ {t | t.increments ∈ A} from ht),
      Set.indicator_of_notMem (show t.increments ∉ {xs | IsTreeExcursion xs ∧ xs ∈ A}
        from fun h => ht h.2)]

/-- The full DFS exploration law equals the actual infinite-iid walk stopped at its first hit. -/
theorem stopped_dfs_law (μ : PMF ℕ)
    (hm : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure) ≤ 1) (hne : μ 1 ≠ 1)
    (A : Set (List ℤ)) :
    sequenceLaw μ {ω | firstPassageWord ω ∈ A} =
      LocallyFinite.bienaymeLaw μ.toMeasure
        (PlaneTree.toLocallyFinite '' {t : PlaneTree | t.increments ∈ A}) := by
  rw [firstPassageWord_mass_eq_tsum_tree μ hm hne, bienayme_code_image_mass]

/-- The BFS exploration has the same stopped iid-walk law, on every word event. -/
theorem stopped_bfs_law (μ : PMF ℕ)
    (hm : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure) ≤ 1) (hne : μ 1 ≠ 1)
    (A : Set (List ℤ)) :
    sequenceLaw μ {ω | firstPassageWord ω ∈ A} =
      LocallyFinite.bienaymeLaw μ.toMeasure
        (PlaneTree.toLocallyFinite ''
          {t : PlaneTree | PlaneForest.breadthFirstIncrements [t] ∈ A}) := by
  rw [firstPassageWord_mass_eq_tsum_tree μ hm hne, bienayme_code_image_mass,
    tsum_weight_dfs_event, PlaneTree.tsum_weight_breadthFirst_event]

end CriticalTrees.Walk
