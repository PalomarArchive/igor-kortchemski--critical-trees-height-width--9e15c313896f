module

public import CriticalTrees.Law.Labeling
public import CriticalTrees.Tree.PlaneFiber
public import CriticalTrees.Tree.VertexWeight

/-! # Laws of uniform labels and of forgetting sibling order -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace CriticalTrees.Law

noncomputable section

theorem mem_labelings {n : ℕ} (t : PlaneTree) (ht : t.size = n)
    (p : LabeledPlaneTree n) : p ∈ labelings t ht ↔ p.tree = t := by
  classical
  constructor
  · intro hp
    obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hp
    exact congrArg LabeledPlaneTree.tree hl.symm
  · intro hp
    cases p with
    | mk s hs l =>
      dsimp only at hp
      subst s
      exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩

theorem card_labelings {n : ℕ} (t : PlaneTree) (ht : t.size = n) :
    (labelings t ht).card = n.factorial := by
  classical
  rw [labelings, Finset.card_image_of_injective]
  · exact t.card_labelings ht
  · intro a b h
    cases h
    rfl

theorem labelings_nonempty {n : ℕ} (t : PlaneTree) (ht : t.size = n) :
    (labelings t ht).Nonempty := by
  rw [← Finset.card_pos, card_labelings]
  exact Nat.factorial_pos _

theorem uniformLabelLaw_singleton {n : ℕ} (t : PlaneTree) (ht : t.size = n)
    (p : LabeledPlaneTree n) :
    uniformLabelLaw t ht {p} = if p.tree = t then (n.factorial : ℝ≥0∞)⁻¹ else 0 := by
  simp only [uniformLabelLaw, Measure.uniformOfFinset_apply_singleton, mem_labelings,
    card_labelings]

theorem map_uniformLabelLaw_tree {n : ℕ} (t : PlaneTree) (ht : t.size = n) :
    Measure.map LabeledPlaneTree.tree (uniformLabelLaw t ht) = Measure.dirac t := by
  classical
  ext s hs
  rw [Measure.map_apply measurable_from_top hs, uniformLabelLaw,
    Measure.uniformOfFinset_apply, Measure.dirac_apply' _ hs]
  by_cases hts : t ∈ s
  · have hfilter : (labelings t ht).filter (fun p => p ∈ LabeledPlaneTree.tree ⁻¹' s) =
        labelings t ht := by
      apply Finset.filter_eq_self.mpr
      intro p hp
      simpa only [Set.mem_preimage, (mem_labelings t ht p).mp hp] using hts
    rw [hfilter, card_labelings]
    simp only [Set.indicator_of_mem hts, Pi.one_apply]
    exact ENNReal.div_self (by exact_mod_cast Nat.factorial_ne_zero n) (by simp)
  · have hfilter : (labelings t ht).filter (fun p => p ∈ LabeledPlaneTree.tree ⁻¹' s) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro p hp hps
      apply hts
      simpa only [Set.mem_preimage, (mem_labelings t ht p).mp hp] using hps
    rw [hfilter]
    simp [hts, ENNReal.zero_div]

theorem labeledPlaneLaw_singleton (μ : PMF ℕ) (n : ℕ) (p : LabeledPlaneTree n) :
    labeledPlaneLaw μ n {p} =
      p.tree.weight μ / ((n.factorial : ℝ≥0∞) * sizeMass μ n) := by
  classical
  rw [labeledPlaneLaw, Measure.sum_apply _ (measurableSet_singleton p)]
  simp only [Measure.smul_apply, smul_eq_mul, uniformLabelLaw_singleton]
  rw [tsum_eq_single (⟨p.tree, p.size_eq⟩ : {t : PlaneTree // t.size = n})]
  · rw [ite_eq_left rfl, sizeLaw_singleton, treeMass, ite_eq_left p.size_eq]
    rw [div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl (by exact_mod_cast Nat.factorial_ne_zero n)) (Or.inl (by simp))]
    change p.tree.weight μ * (sizeMass μ n)⁻¹ * (n.factorial : ℝ≥0∞)⁻¹ =
      p.tree.weight μ * ((n.factorial : ℝ≥0∞)⁻¹ * (sizeMass μ n)⁻¹)
    ac_rfl
  · intro t ht
    have hne : p.tree ≠ t.val := by
      intro h
      apply ht
      exact Subtype.ext h.symm
    simp [hne]

/-- Removing only the uniform labels returns the actual conditioned plane-tree law. -/
theorem map_labeledPlaneLaw_tree (μ : PMF ℕ) (n : ℕ) :
    Measure.map LabeledPlaneTree.tree (labeledPlaneLaw μ n) = sizeLaw μ n := by
  classical
  rw [labeledPlaneLaw, Measure.map_sum measurable_from_top.aemeasurable]
  simp_rw [Measure.map_smul _ measurable_from_top.aemeasurable, map_uniformLabelLaw_tree]
  apply Measure.ext_of_singleton
  intro t
  rw [Measure.sum_apply _ (measurableSet_singleton t)]
  simp only [Measure.smul_apply, smul_eq_mul]
  by_cases ht : t.size = n
  · rw [tsum_eq_single (⟨t, ht⟩ : {t : PlaneTree // t.size = n})]
    · simp
    · intro s hs
      have hne : s.val ≠ t := fun h => hs (Subtype.ext h)
      simp [hne]
  · trans ∑' _s : {s : PlaneTree // s.size = n}, (0 : ℝ≥0∞)
    · apply tsum_congr
      intro s
      have hne : s.val ≠ t := by
        intro h
        exact ht (h ▸ s.property)
      simp [hne]
    · rw [tsum_zero, sizeLaw_singleton, treeMass, ite_eq_right ht, ENNReal.zero_div]

theorem isProbabilityMeasure_labeledPlaneLaw (μ : PMF ℕ) {n : ℕ}
    (hn : Admissible μ n) : IsProbabilityMeasure (labeledPlaneLaw μ n) := by
  have := isProbabilityMeasure_sizeLaw μ hn
  have : IsProbabilityMeasure
      (Measure.map LabeledPlaneTree.tree (labeledPlaneLaw μ n)) := by
    rw [map_labeledPlaneLaw_tree]
    infer_instance
  exact Measure.isProbabilityMeasure_of_map
    (f := LabeledPlaneTree.tree) (μ := labeledPlaneLaw μ n)
    measurable_from_top.aemeasurable

theorem isProbabilityMeasure_labeledTreeLaw (μ : PMF ℕ) {n : ℕ}
    (hn : Admissible μ n) : IsProbabilityMeasure (labeledTreeLaw μ n) := by
  have := isProbabilityMeasure_labeledPlaneLaw μ hn
  unfold labeledTreeLaw
  infer_instance

/-- Every numerator on an inadmissible size class vanishes. -/
theorem weight_eq_zero_of_sizeMass_eq_zero (μ : PMF ℕ) {n : ℕ}
    (hz : sizeMass μ n = 0) (t : PlaneTree) (ht : t.size = n) : t.weight μ = 0 := by
  by_contra hw
  exact ((sizeMass_ne_zero_iff μ n).mpr ⟨t, ht, hw⟩) hz

/-- The same zero-numerator fact for an actual labelled nonplane tree. -/
theorem prod_degree_eq_zero_of_sizeMass_eq_zero (μ : PMF ℕ) {n : ℕ}
    (hz : sizeMass μ n = 0) (T : LabeledTree n) : (∏ i : Fin n, μ (T.degree i)) = 0 := by
  let O : ∀ v, T.ChildOrder v := T.defaultChildOrder
  have h := weight_eq_zero_of_sizeMass_eq_zero μ hz (T.realize O).tree (T.realize O).size_eq
  rw [LabeledPlaneTree.weight_eq_prod_forget_degree, T.forget_realize O] at h
  exact h

/-- All actual plane realizations of a fixed labelled tree have the same atom. -/
theorem labeledPlaneLaw_singleton_of_forget (μ : PMF ℕ) {n : ℕ}
    (T : LabeledTree n) (p : LabeledPlaneTree n) (hp : p.forget = T) :
    labeledPlaneLaw μ n {p} =
      (∏ i : Fin n, μ (T.degree i)) / ((n.factorial : ℝ≥0∞) * sizeMass μ n) := by
  rw [labeledPlaneLaw_singleton, p.weight_eq_prod_forget_degree μ, hp]

/-- Summing the actual plane fibre gives the exact labelled nonplane atom. -/
theorem labeledTreeLaw_singleton (μ : PMF ℕ) (n : ℕ) (T : LabeledTree n) :
    labeledTreeLaw μ n {T} =
      (∏ i : Fin n, (T.degree i).factorial : ℕ) * (∏ i : Fin n, μ (T.degree i)) /
        ((n.factorial : ℝ≥0∞) * sizeMass μ n) := by
  classical
  let : Fintype (LabeledPlaneTree n) := Fintype.ofFinite _
  let F : Finset (LabeledPlaneTree n) := Finset.univ.filter (fun p => p.forget = T)
  have hF : (F : Set (LabeledPlaneTree n)) = LabeledPlaneTree.forget ⁻¹' {T} := by
    ext p
    simp [F]
  have hcard : F.card = ∏ i : Fin n, (T.degree i).factorial := by
    rw [← T.card_planeFiber, Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype _).symm
  rw [labeledTreeLaw, Measure.map_apply measurable_from_top (measurableSet_singleton T), ← hF]
  rw [Probability.measure_finset_eq_card_mul (labeledPlaneLaw μ n) F
    ((∏ i : Fin n, μ (T.degree i)) / ((n.factorial : ℝ≥0∞) * sizeMass μ n))]
  · rw [hcard, mul_div_assoc]
  · intro p hp
    exact labeledPlaneLaw_singleton_of_forget μ T p (Finset.mem_filter.mp hp).2

theorem coe_degreeFinset {n : ℕ} (d : Fin n → ℕ) :
    (degreeFinset d : Set (LabeledTree n)) = degreeEvent d := by
  classical
  ext T
  simp [degreeFinset, degreeEvent]

/-- On a positive exact-degree event, the actual sampled labelled tree is uniform. -/
theorem cond_labeledTreeLaw_degreeEvent (μ : PMF ℕ) (n : ℕ) (d : Fin n → ℕ)
    (hn : Admissible μ n) (_hd : (∑ i : Fin n, d i) + 1 = n)
    (hpos : 0 < labeledTreeLaw μ n (degreeEvent d)) :
    ProbabilityTheory.cond (labeledTreeLaw μ n) (degreeEvent d) =
      Measure.uniformOfFinset (degreeFinset d) := by
  classical
  have := isProbabilityMeasure_labeledTreeLaw μ hn
  rw [← coe_degreeFinset d] at hpos ⊢
  apply Probability.cond_finset_eq_uniformOfFinset_of_pos _ _ hpos
  intro x hx y hy
  have hx' : x.degree = d := by
    have := hx
    change x ∈ (degreeFinset d : Set (LabeledTree n)) at this
    rwa [coe_degreeFinset] at this
  have hy' : y.degree = d := by
    have := hy
    change y ∈ (degreeFinset d : Set (LabeledTree n)) at this
    rwa [coe_degreeFinset] at this
  rw [labeledTreeLaw_singleton, labeledTreeLaw_singleton, hx', hy']

end
end CriticalTrees.Law
