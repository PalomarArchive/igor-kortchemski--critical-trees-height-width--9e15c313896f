module

public import CriticalTrees.Optimality.StochasticOrderFibers

/-! # Counting an oriented cut fibre by admissible subsets -/

@[expose] public section

namespace CriticalTrees.Optimality

variable {n : ℕ}

noncomputable def degreeCutChoices (T : LabeledTree n) (i j : Fin n) (k : ℕ) :
    Finset (Finset (Fin n)) := by
  classical
  exact ((cutSet T i j).powersetCard k).filter (fun S =>
    (cutAnchor T i j i = T.root ∨ cutAnchor T i j i ∉ S) ∧
    (cutAnchor T i j j = T.root ∨ cutAnchor T i j j ∈ S))

noncomputable def orientedDegreeTrees (T : LabeledTree n) (i j : Fin n)
    (d : Fin n → ℕ) : Finset (LabeledTree n) :=
  (Law.degreeFinset d).filter (fun U => cutKey U i j = cutKey T i j)

@[simp] theorem mem_orientedDegreeTrees (T U : LabeledTree n) (i j : Fin n)
    (d : Fin n → ℕ) : U ∈ orientedDegreeTrees T i j d ↔
      U.degree = d ∧ cutKey U i j = cutKey T i j := by
  simp [orientedDegreeTrees, Law.degreeFinset]

theorem degree_reconstruction_eq (T U : LabeledTree n) {i j : Fin n}
    (hij : i ≠ j) (S : Finset (Fin n)) (hS : S ⊆ cutSet T i j)
    (hr : U.root = T.root) (hp : U.parent = rebuiltParent T i j S)
    (d : Fin n → ℕ) (hcard : S.card = d i)
    (hsum : d i + d j = (cutSet T i j).card)
    (hother : ∀ k, k ≠ i → k ≠ j → d k = T.degree k) : U.degree = d := by
  funext k
  by_cases hki : k = i
  · subst k
    exact (degree_first_reconstruction T U hij S hS hr hp).trans hcard
  by_cases hkj : k = j
  · subst k
    rw [degree_second_reconstruction T U hij S hS hr hp, hcard, ← hsum]
    omega
  exact (degree_other_reconstruction T U S hr hp hki hkj).trans (hother k hki hkj).symm

/-- Arbitrary subset events transport through the oriented cut-fibre
bijection. The degree constraints are explicit and contain no height premise. -/
theorem orientedDegreeTrees_card_filter (T : LabeledTree n) {i j : Fin n}
    (hij : i ≠ j) (d : Fin n → ℕ)
    (hsum : d i + d j = (cutSet T i j).card)
    (hother : ∀ k, k ≠ i → k ≠ j → d k = T.degree k)
    (p : Finset (Fin n) → Prop) [DecidablePred p] :
    ((orientedDegreeTrees T i j d).filter (fun U => p (firstChildren U i))).card =
      ((degreeCutChoices T i j (d i)).filter p).card := by
  classical
  apply Finset.card_bij (fun U _ => firstChildren U i)
  · intro U hU
    obtain ⟨hU, hpU⟩ := Finset.mem_filter.mp hU
    obtain ⟨hdU, hkey⟩ := (mem_orientedDegreeTrees T U i j d).mp hU
    have hs := (cutFiberEquiv T hij ⟨U, hkey⟩).property
    change firstChildren U i ⊆ cutSet T i j ∧ _ at hs
    have hcard : (firstChildren U i).card = d i := by rw [firstChildren_card, hdU]
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hs.1, hcard⟩, hs.2⟩, hpU⟩
  · intro U hU V hV hsame
    have hkeyU := ((mem_orientedDegreeTrees T U i j d).mp (Finset.mem_filter.mp hU).1).2
    have hkeyV := ((mem_orientedDegreeTrees T V i j d).mp (Finset.mem_filter.mp hV).1).2
    exact tree_eq_of_cutParents_firstChildren i j
      ((congrArg Prod.fst hkeyU).trans (congrArg Prod.fst hkeyV).symm)
      ((congrArg Prod.snd hkeyU).trans (congrArg Prod.snd hkeyV).symm) hsame
  · intro S hS
    obtain ⟨hS, hpS⟩ := Finset.mem_filter.mp hS
    obtain ⟨hScard, hcrit⟩ := Finset.mem_filter.mp hS
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hScard
    let U := reattach T i j S hcrit.1 hcrit.2
    have hfirst : firstChildren U i = S :=
      firstChildren_reconstruction T U hij S hsub rfl rfl
    refine ⟨U, Finset.mem_filter.mpr ⟨?_, by rwa [hfirst]⟩, hfirst⟩
    apply (mem_orientedDegreeTrees T U i j d).mpr
    constructor
    · exact degree_reconstruction_eq T U hij S hsub rfl rfl d hcard hsum hother
    · apply Prod.ext
      · rfl
      · exact cutParents_reconstruction T U i j S rfl rfl

theorem orientedDegreeTrees_card (T : LabeledTree n) {i j : Fin n}
    (hij : i ≠ j) (d : Fin n → ℕ)
    (hsum : d i + d j = (cutSet T i j).card)
    (hother : ∀ k, k ≠ i → k ≠ j → d k = T.degree k) :
    (orientedDegreeTrees T i j d).card = (degreeCutChoices T i j (d i)).card := by
  simpa using orientedDegreeTrees_card_filter T hij d hsum hother (fun _ => True)

theorem degreeCutChoices_caseA (T : LabeledTree n) (i j : Fin n) (k : ℕ)
    (hi : cutAnchor T i j i = T.root) (hj : cutAnchor T i j j = T.root) :
    degreeCutChoices T i j k = (cutSet T i j).powersetCard k := by
  classical
  simp [degreeCutChoices, hi, hj]

theorem degreeCutChoices_caseB (T : LabeledTree n) (i j : Fin n) (k : ℕ)
    (hi : cutAnchor T i j i = T.root) (hj : cutAnchor T i j j ≠ T.root) :
    degreeCutChoices T i j k =
      ((cutSet T i j).powersetCard k).filter (fun S => cutAnchor T i j j ∈ S) := by
  classical
  simp [degreeCutChoices, hi, hj]

theorem degreeCutChoices_caseC (T : LabeledTree n) (i j : Fin n) (k : ℕ)
    (hi : cutAnchor T i j i ≠ T.root) (hj : cutAnchor T i j j = T.root) :
    degreeCutChoices T i j k = ((cutSet T i j).erase (cutAnchor T i j i)).powersetCard k := by
  classical
  ext S
  simp only [degreeCutChoices, Finset.mem_filter, Finset.mem_powersetCard,
    hi, hj, false_or, true_or, and_true, Finset.subset_erase]
  tauto

theorem degreeCutChoices_card_caseA (T : LabeledTree n) (i j : Fin n) (k : ℕ)
    (hi : cutAnchor T i j i = T.root) (hj : cutAnchor T i j j = T.root) :
    (degreeCutChoices T i j k).card = (cutSet T i j).card.choose k := by
  rw [degreeCutChoices_caseA T i j k hi hj, Finset.card_powersetCard]

theorem degreeCutChoices_card_caseB (T : LabeledTree n) (i j : Fin n) (k : ℕ)
    (hi : cutAnchor T i j i = T.root) (hj : cutAnchor T i j j ≠ T.root)
    (hk : k ≤ (cutSet T i j).card) :
    (degreeCutChoices T i j k).card =
      ((cutSet T i j).card - 1).choose ((cutSet T i j).card - k) := by
  classical
  have hρ := (cutAnchor_boundary T i j j).resolve_left hj
  have hpos : 0 < (cutSet T i j).card := Finset.card_pos.mpr ⟨_, hρ⟩
  rw [degreeCutChoices_caseB T i j k hi hj]
  by_cases hk0 : k = 0
  · subst k
    simp [Nat.choose_eq_zero_of_lt (by omega : (cutSet T i j).card - 1 < (cutSet T i j).card)]
  · have heq :
        ((cutSet T i j).powersetCard k).filter (fun S => cutAnchor T i j j ∈ S) =
        ((cutSet T i j).powersetCard k).filter (fun S => {cutAnchor T i j j} ⊆ S) := by
      simp only [Finset.singleton_subset_iff]
    rw [heq, Finset.card_filter_powersetCard_subset _ _ k (by simpa using hρ) (by simp; omega)]
    simp only [Finset.card_singleton]
    have hsym := Nat.choose_symm (by omega : k - 1 ≤ (cutSet T i j).card - 1)
    have hsub : (cutSet T i j).card - 1 - (k - 1) = (cutSet T i j).card - k := by omega
    rw [hsub] at hsym
    exact hsym.symm

theorem degreeCutChoices_card_caseC (T : LabeledTree n) (i j : Fin n) (k : ℕ)
    (hi : cutAnchor T i j i ≠ T.root) (hj : cutAnchor T i j j = T.root) :
    (degreeCutChoices T i j k).card = ((cutSet T i j).card - 1).choose k := by
  have hρ := (cutAnchor_boundary T i j i).resolve_left hi
  rw [degreeCutChoices_caseC T i j k hi hj, Finset.card_powersetCard,
    Finset.card_erase_of_mem hρ]

end CriticalTrees.Optimality
