module

public import CriticalTrees.Optimality.StochasticOrderReconstruction

/-! # The exact fibre of a fixed root and cut parent map -/

@[expose] public section

namespace CriticalTrees.Optimality

variable {n : ℕ}

/-- Root and oriented cut-forest data. -/
def cutKey (T : LabeledTree n) (i j : Fin n) :
    Fin n × (Fin n → Option (Fin n)) := (T.root, cutParents T i j)

theorem parent_eq_rebuiltParent (T U : LabeledTree n) (i j : Fin n)
    (hf : cutParents U i j = cutParents T i j) :
    U.parent = rebuiltParent T i j (firstChildren U i) := by
  funext v
  rw [parent_eq_cutParents U i j v]
  unfold rebuiltParent
  rw [hf]
  rfl

theorem firstChildren_subset_cutSet (T U : LabeledTree n) (i j : Fin n)
    (hf : cutParents U i j = cutParents T i j) : firstChildren U i ⊆ cutSet T i j := by
  intro v hv
  have hh : v ≠ U.root ∧ U.parent v = i := by
    simpa only [firstChildren, Finset.mem_filter, Finset.mem_univ, true_and] using hv
  rw [← cutParents_eq_none_iff, ← hf]
  exact (cutParents_eq_none_iff U i j v).mpr ((mem_cutSet U i j v).mpr ⟨hh.1, Or.inl hh.2⟩)

theorem cutParents_reconstruction (T U : LabeledTree n) (i j : Fin n)
    (S : Finset (Fin n)) (hr : U.root = T.root) (hp : U.parent = rebuiltParent T i j S) :
    cutParents U i j = cutParents T i j := by
  funext v
  by_cases hv : v ∈ cutSet T i j
  · have hne : v ≠ U.root := by simpa only [hr] using ((mem_cutSet T i j v).mp hv).1
    have hpv : U.parent v = if v ∈ S then i else j := by
      rw [hp, rebuiltParent_of_cut T i j S hv]
    have hhub : U.parent v = i ∨ U.parent v = j := by
      rw [hpv]
      split <;> simp
    rw [(cutParents_eq_none_iff U i j v).mpr ((mem_cutSet U i j v).mpr ⟨hne, hhub⟩),
      (cutParents_eq_none_iff T i j v).mpr hv]
  · have hpv : U.parent v = T.parent v := by rw [hp, rebuiltParent_of_not_cut T i j S hv]
    simp only [cutParents, hr, hpv]

theorem firstChildren_reconstruction (T U : LabeledTree n) {i j : Fin n}
    (hij : i ≠ j) (S : Finset (Fin n)) (hS : S ⊆ cutSet T i j)
    (hr : U.root = T.root) (hp : U.parent = rebuiltParent T i j S) :
    firstChildren U i = S := by
  ext v
  constructor
  · intro hv
    have hh : v ≠ U.root ∧ U.parent v = i := by
      simpa only [firstChildren, Finset.mem_filter, Finset.mem_univ, true_and] using hv
    by_contra hs
    by_cases hc : v ∈ cutSet T i j
    · have hpv : U.parent v = j := by rw [hp, rebuiltParent_of_cut T i j S hc, ite_eq_right hs]
      exact hij (hh.2.symm.trans hpv)
    · have hpv : T.parent v = i := by
        rw [hp, rebuiltParent_of_not_cut T i j S hc] at hh
        exact hh.2
      exact hc ((mem_cutSet T i j v).mpr ⟨by simpa only [hr] using hh.1, Or.inl hpv⟩)
  · intro hs
    have hc := (mem_cutSet T i j v).mp (hS hs)
    have hpv : U.parent v = i := by
      rw [hp, rebuiltParent_of_cut T i j S (hS hs), ite_eq_left hs]
    simp [firstChildren, hr, hc.1, hpv]

/-- Valid subset parameters for the oriented cut fibre. -/
def CutChoices (T : LabeledTree n) (i j : Fin n) :=
  {S : Finset (Fin n) // S ⊆ cutSet T i j ∧
    (cutAnchor T i j i = T.root ∨ cutAnchor T i j i ∉ S) ∧
    (cutAnchor T i j j = T.root ∨ cutAnchor T i j j ∈ S)}

/-- The oriented cut fibre contains exactly the admissible reconstructions. -/
def cutFiberEquiv (T : LabeledTree n) {i j : Fin n} (hij : i ≠ j) :
    {U : LabeledTree n // cutKey U i j = cutKey T i j} ≃ CutChoices T i j where
  toFun U := by
    have hr : U.val.root = T.root := congrArg Prod.fst U.property
    have hf : cutParents U.val i j = cutParents T i j := congrArg Prod.snd U.property
    have hp := parent_eq_rebuiltParent T U.val i j hf
    refine ⟨firstChildren U.val i, firstChildren_subset_cutSet T U.val i j hf, ?_⟩
    apply (rebuiltParent_connected_iff T i j _).mp
    intro v
    rw [← hp, ← hr]
    exact U.val.reachesRoot v
  invFun S := ⟨reattach T i j S.val S.property.2.1 S.property.2.2, by
    apply Prod.ext
    · rfl
    · exact cutParents_reconstruction T _ i j S.val rfl rfl⟩
  left_inv U := by
    apply Subtype.ext
    apply LabeledTree.ext
    · exact (congrArg Prod.fst U.property).symm
    · exact (parent_eq_rebuiltParent T U.val i j (congrArg Prod.snd U.property)).symm
  right_inv S := by
    apply Subtype.ext
    exact firstChildren_reconstruction T _ hij S.val S.property.1 rfl rfl

theorem degree_first_reconstruction (T U : LabeledTree n) {i j : Fin n}
    (hij : i ≠ j) (S : Finset (Fin n)) (hS : S ⊆ cutSet T i j)
    (hr : U.root = T.root) (hp : U.parent = rebuiltParent T i j S) :
    U.degree i = S.card := by
  rw [← firstChildren_card, firstChildren_reconstruction T U hij S hS hr hp]

theorem degree_second_reconstruction (T U : LabeledTree n) {i j : Fin n}
    (hij : i ≠ j) (S : Finset (Fin n)) (hS : S ⊆ cutSet T i j)
    (hr : U.root = T.root) (hp : U.parent = rebuiltParent T i j S) :
    U.degree j = (cutSet T i j).card - S.card := by
  have hf := cutParents_reconstruction T U i j S hr hp
  have heq : cutSet U i j = cutSet T i j := by
    ext v
    rw [← cutParents_eq_none_iff, ← cutParents_eq_none_iff, hf]
  have hd := cutSet_card U hij
  rw [heq, degree_first_reconstruction T U hij S hS hr hp] at hd
  omega

theorem degree_other_reconstruction (T U : LabeledTree n) {i j : Fin n}
    (S : Finset (Fin n)) (hr : U.root = T.root) (hp : U.parent = rebuiltParent T i j S)
    {k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) : U.degree k = T.degree k := by
  rw [degree_eq_card_cutParents U i j k hki hkj, degree_eq_card_cutParents T i j k hki hkj,
    hr, cutParents_reconstruction T U i j S hr hp]

end CriticalTrees.Optimality
