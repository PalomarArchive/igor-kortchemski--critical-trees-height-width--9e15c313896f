module

public import CriticalTrees.Cauchy.HeightLimitDet
public import CriticalTrees.Tree.Mirror

/-! # Mirror symmetry of the size law and the total-variation transfer for tree events -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace CriticalTrees.Cauchy

theorem cumulativePath_injective : Function.Injective cumulativePath := by
  intro xs ys h
  have hl : xs.length = ys.length := by simpa using congrArg List.length h
  apply List.ext_getElem hl
  intro i h1 h2
  have e1 := cumulativePath_succ xs i h1
  have e2 := cumulativePath_succ ys i h2
  have g : ∀ k (hk : k < (cumulativePath xs).length),
      (cumulativePath xs)[k] = (cumulativePath ys)[k]'(h ▸ hk) := fun k hk =>
    List.getElem_of_eq h hk
  have g1 := g (i + 1) (by simp; omega)
  have g0 := g i (by simp; omega)
  omega

theorem sizeLaw_apply (μ : PMF ℕ) (n : ℕ) (A : Set PlaneTree) :
    Law.sizeLaw μ n A =
      (Law.sizeMass μ n)⁻¹ * ∑' t, Law.treeMass μ n t * A.indicator 1 t := by
  have hA : MeasurableSet A := MeasurableSpace.measurableSet_top
  rw [Law.sizeLaw, Measure.smul_apply, Law.finiteSizeMeasure, Measure.sum_apply _ hA]
  simp [Measure.dirac_apply' _ hA]

/-- Reflecting every sibling order preserves the size-conditioned law. -/
theorem sizeLaw_mirror_preimage (μ : PMF ℕ) (n : ℕ) (A : Set PlaneTree) :
    Law.sizeLaw μ n (PlaneTree.mirror ⁻¹' A) = Law.sizeLaw μ n A := by
  rw [sizeLaw_apply, sizeLaw_apply]
  congr 1
  let e : PlaneTree ≃ PlaneTree := Function.Involutive.toPerm PlaneTree.mirror PlaneTree.mirror_mirror
  rw [← e.tsum_eq (fun t => Law.treeMass μ n t * A.indicator 1 t)]
  refine tsum_congr fun t => ?_
  show Law.treeMass μ n t * (PlaneTree.mirror ⁻¹' A).indicator 1 t =
    Law.treeMass μ n (PlaneTree.mirror t) * A.indicator 1 (PlaneTree.mirror t)
  rw [Law.treeMass_mirror]
  by_cases ht : PlaneTree.mirror t ∈ A <;> simp [Set.indicator, ht]

theorem sizeLaw_toReal_mono (μ : PMF ℕ) (n : ℕ) {A B : Set PlaneTree} (h : A ⊆ B) :
    (Law.sizeLaw μ n A).toReal ≤ (Law.sizeLaw μ n B).toReal :=
  ENNReal.toReal_mono (sizeLaw_ne_top μ n B) (measure_mono h)

theorem sizeLaw_toReal_union_le (μ : PMF ℕ) (n : ℕ) (A B : Set PlaneTree) :
    (Law.sizeLaw μ n (A ∪ B)).toReal ≤
      (Law.sizeLaw μ n A).toReal + (Law.sizeLaw μ n B).toReal := by
  rw [← ENNReal.toReal_add (sizeLaw_ne_top μ n A) (sizeLaw_ne_top μ n B)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨sizeLaw_ne_top μ n _, sizeLaw_ne_top μ n _⟩)
    (measure_union_le _ _)

theorem sizeLaw_mirror_toReal (μ : PMF ℕ) (n : ℕ) (A : Set PlaneTree) :
    (Law.sizeLaw μ n (PlaneTree.mirror ⁻¹' A)).toReal = (Law.sizeLaw μ n A).toReal := by
  rw [sizeLaw_mirror_preimage]

/-- The event of the artificial excursion that decodes into a tree of the set `Q`. -/
def artificialTreeEvent (n : ℕ) (Q : Set PlaneTree) : Set (Fin (n - 1) → ℕ) :=
  {ω | ∃ t ∈ Q, PlaneTree.ofIncrements? (artificialWord n ω) = some t}

/-- Transfer of a tree event through the total-variation approximation of the DFS path. -/
theorem sizeLaw_le_artificial (μ : PMF ℕ) (n : ℕ) {η : ℝ}
    (hd : ∀ A : Set (List ℤ),
      |(Law.sizeLaw μ n {t : PlaneTree | t.dfsPath ∈ A}).toReal - artificialProb μ n A| ≤ η)
    (Q : Set PlaneTree) :
    (Law.sizeLaw μ n Q).toReal ≤
      ((Measure.pi fun _ : Fin (n - 1) => μ.toMeasure) (artificialTreeEvent n Q)).toReal + η := by
  set A : Set (List ℤ) := {p | ∃ t ∈ Q, t.dfsPath = p} with hA
  have h1 : (Law.sizeLaw μ n Q).toReal ≤
      (Law.sizeLaw μ n {t : PlaneTree | t.dfsPath ∈ A}).toReal :=
    sizeLaw_toReal_mono μ n fun t ht => ⟨t, ht, rfl⟩
  have h2 : artificialProb μ n A ≤
      ((Measure.pi fun _ : Fin (n - 1) => μ.toMeasure) (artificialTreeEvent n Q)).toReal := by
    unfold artificialProb
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro ω hω
    obtain ⟨t, htQ, hte⟩ := hω
    refine ⟨t, htQ, ?_⟩
    have : t.increments = artificialWord n ω := cumulativePath_injective hte
    exact PlaneTree.ofIncrements?_eq_some_iff.mpr this
  have h3 := (abs_le.mp (hd A)).2
  linarith

end CriticalTrees.Cauchy
