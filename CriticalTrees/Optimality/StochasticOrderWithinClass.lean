module

public import CriticalTrees.Optimality.StochasticOrderClassHeight

/-! # Identification of class height fractions with basket fractions -/

@[expose] public section

namespace CriticalTrees.Optimality

variable {n : ℕ}

theorem tagged_subset_fraction {α : Type*} [DecidableEq α]
    (s : Finset α) (k l : ℕ) (p : Finset α → Prop) [DecidablePred p] :
    ((((s.powersetCard k).filter p).card : ℝ) + ((s.powersetCard l).filter p).card) /
      ((s.powersetCard k).card + (s.powersetCard l).card) =
    (((s.powersetCard k ∪ s.powersetCard l).filter p).card : ℝ) /
      (s.powersetCard k ∪ s.powersetCard l).card := by
  classical
  by_cases hkl : k = l
  · subst l
    rw [Finset.union_self, ← mul_two, ← mul_two]
    exact mul_div_mul_right _ _ (by norm_num : (2 : ℝ) ≠ 0)
  · have hd : Disjoint (s.powersetCard k) (s.powersetCard l) := by
      apply Finset.disjoint_left.mpr
      intro A hk hl
      exact hkl ((Finset.mem_powersetCard.mp hk).2.symm.trans (Finset.mem_powersetCard.mp hl).2)
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd),
      Finset.card_union_of_disjoint hd, Nat.cast_add, Nat.cast_add]

theorem cutClassHeightCDF_caseA (T : LabeledTree n) {i j : Fin n} (hij : i ≠ j)
    (d : Fin n → ℕ) (hsum : d i + d j = (cutSet T i j).card)
    (hother : ∀ k, k ≠ i → k ≠ j → d k = T.degree k)
    (hi : cutAnchor T i j i = T.root) (hj : cutAnchor T i j j = T.root) (x : ℕ) :
    cutClassHeightCDF T i j d x =
      Probability.basketHeightFraction (cutSet T i j) (d i) (d j)
        (fun r => 1 + cutComponentHeight T i j r) (cutComponentHeight T i j T.root)
        (cutDepth T i j i) (cutDepth T i j j) x := by
  classical
  let f := fun S => Probability.basketHeight (cutSet T i j) S
    (fun r => 1 + cutComponentHeight T i j r) (cutComponentHeight T i j T.root)
    (cutDepth T i j i) (cutDepth T i j j)
  have hf (U : LabeledTree n) (hU : cutKey U i j = cutKey T i j) :
      U.height = f (firstChildren U i) := by
    have hp := parent_eq_rebuiltParent T U i j (congrArg Prod.snd hU)
    exact height_caseA T U i j (firstChildren U i) (congrArg Prod.fst hU) hp
      (firstChildren_subset_cutSet T U i j (congrArg Prod.snd hU)) hi hj
  rw [cutClassHeightCDF_eq_choices T hij d hsum hother f hf x,
    degreeCutChoices_caseA T i j (d i) hi hj, degreeCutChoices_caseA T i j (d j) hi hj]
  exact tagged_subset_fraction _ _ _ (fun S => f S ≤ x)

/-- Within-class domination in case A, at every natural height threshold. -/
theorem class_height_caseA_step (T : LabeledTree n) {i j : Fin n} (hij : i ≠ j)
    (E D : Fin n → ℕ) (hijdeg : E j ≤ E i) (hm : 1 ≤ E j)
    (hDi : D i = E i + 1) (hDj : D j = E j - 1)
    (hDother : ∀ k, k ≠ i → k ≠ j → D k = E k)
    (hsum : E i + E j = (cutSet T i j).card)
    (hother : ∀ k, k ≠ i → k ≠ j → E k = T.degree k)
    (hi : cutAnchor T i j i = T.root) (hj : cutAnchor T i j j = T.root) (x : ℕ) :
    cutClassHeightCDF T i j E x ≤ cutClassHeightCDF T i j D x := by
  have hsumD : D i + D j = (cutSet T i j).card := by omega
  have hotherD : ∀ k, k ≠ i → k ≠ j → D k = T.degree k :=
    fun k hki hkj => (hDother k hki hkj).trans (hother k hki hkj)
  rw [cutClassHeightCDF_caseA T hij E hsum hother hi hj x,
    cutClassHeightCDF_caseA T hij D hsumD hotherD hi hj x]
  have hEj : E j = (cutSet T i j).card - E i := by omega
  have hDj' : D j = (cutSet T i j).card - (E i + 1) := by omega
  rw [hEj, hDi, hDj']
  exact Probability.eggsBasket_height_unordered _ _ _ _ _ x (by omega) (by omega) (by omega)

end CriticalTrees.Optimality
