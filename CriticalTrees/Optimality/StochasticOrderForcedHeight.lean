module

public import CriticalTrees.Optimality.StochasticOrderWithinClass
public import CriticalTrees.Optimality.StochasticOrderForcedChoices

/-! # Height comparison when one connecting component is forced -/

@[expose] public section

namespace CriticalTrees.Optimality

variable {n : ℕ}

theorem height_caseC (T U : LabeledTree n) (i j : Fin n)
    (S : Finset (Fin n)) (hr : U.root = T.root) (hp : U.parent = rebuiltParent T i j S)
    (hi : cutAnchor T i j i ≠ T.root) (hj : cutAnchor T i j j = T.root)
    (hS : S ⊆ (cutSet T i j).erase (cutAnchor T i j i)) :
    U.height =
      max (max (cutComponentHeight T i j T.root)
        (cutDepth T i j j + 1 + cutComponentHeight T i j (cutAnchor T i j i)))
      (max (cutDepth T i j j + 1 + cutDepth T i j i +
          S.sup (fun r => 1 + cutComponentHeight T i j r))
        (cutDepth T i j j + ((cutSet T i j).erase (cutAnchor T i j i) \ S).sup
          (fun r => 1 + cutComponentHeight T i j r))) := by
  have hρ := (cutAnchor_boundary T i j i).resolve_left hi
  have hsub : S ⊆ cutSet T i j := fun r hrS => Finset.mem_of_mem_erase (hS hrS)
  have hρnot : cutAnchor T i j i ∉ S := (Finset.subset_erase.mp hS).2
  have hdj := depth_root_component T U i j S hr hp hj
  have hdρ := depth_cutRoot_eq T U i j S hr hp hρ
  rw [ite_eq_right hρnot, hdj] at hdρ
  have hdi := depth_eq_cutAnchor_add T U i j S hr hp i
  rw [hdρ] at hdi
  have hsplit : cutSet T i j \ S =
      insert (cutAnchor T i j i) ((cutSet T i j).erase (cutAnchor T i j i) \ S) := by
    ext r
    by_cases heq : r = cutAnchor T i j i
    · subst r
      simp [hρ, hρnot]
    · simp [Finset.mem_sdiff, Finset.mem_erase, heq]
  rw [height_eq_two_baskets T U i j S hr hp hsub, hdi, hdj, hsplit, Finset.sup_insert]
  omega

theorem cutClassHeightCDF_caseB (T : LabeledTree n) {i j : Fin n} (hij : i ≠ j)
    (d : Fin n → ℕ) (hsum : d i + d j = (cutSet T i j).card)
    (hother : ∀ k, k ≠ i → k ≠ j → d k = T.degree k)
    (hi : cutAnchor T i j i = T.root) (hj : cutAnchor T i j j ≠ T.root) (x : ℕ) :
    cutClassHeightCDF T i j d x =
      Probability.basketHeightFraction ((cutSet T i j).erase (cutAnchor T i j j)) (d j) (d i)
        (fun r => 1 + cutComponentHeight T i j r)
        (max (cutComponentHeight T i j T.root)
          (cutDepth T i j i + 1 + cutComponentHeight T i j (cutAnchor T i j j)))
        (cutDepth T i j i + 1 + cutDepth T i j j) (cutDepth T i j i) x := by
  classical
  let s := (cutSet T i j).erase (cutAnchor T i j j)
  let a := fun r => 1 + cutComponentHeight T i j r
  let base := max (cutComponentHeight T i j T.root)
    (cutDepth T i j i + 1 + cutComponentHeight T i j (cutAnchor T i j j))
  let high := cutDepth T i j i + 1 + cutDepth T i j j
  let low := cutDepth T i j i
  let f := fun S => Probability.basketHeight s (cutSet T i j \ S) a base high low
  have hρ := (cutAnchor_boundary T i j j).resolve_left hj
  have hf (U : LabeledTree n) (hU : cutKey U i j = cutKey T i j) :
      U.height = f (firstChildren U i) := by
    have hp := parent_eq_rebuiltParent T U i j (congrArg Prod.snd hU)
    have hsub := firstChildren_subset_cutSet T U i j (congrArg Prod.snd hU)
    have hcrit := (cutFiberEquiv T hij ⟨U, hU⟩).property
    change firstChildren U i ⊆ cutSet T i j ∧ _ at hcrit
    have hρS : cutAnchor T i j j ∈ firstChildren U i := hcrit.2.2.resolve_left hj
    have hB : cutSet T i j \ firstChildren U i ⊆ s := by
      apply Finset.subset_erase.mpr
      exact ⟨Finset.sdiff_subset, by simp [hρS]⟩
    have hp' : U.parent = rebuiltParent T i j (cutSet T i j \ (cutSet T i j \ firstChildren U i)) := by
      rwa [Finset.sdiff_sdiff_eq_self hsub]
    simpa only [f, s, a, base, high, low, Probability.basketHeight, max_comm] using
      height_caseB T U i j (cutSet T i j \ firstChildren U i) (congrArg Prod.fst hU) hp' hi hj hB
  rw [cutClassHeightCDF_eq_choices T hij d hsum hother f hf x]
  have hki : d i ≤ (cutSet T i j).card := by omega
  have hkj : d j ≤ (cutSet T i j).card := by omega
  change (_ + _) / _ = Probability.basketHeightFraction s (d j) (d i) a base high low x
  dsimp only [f]
  rw [degreeCutChoices_complement_count T i j hi hj hki (fun B => Probability.basketHeight s B a base high low ≤ x),
    degreeCutChoices_complement_count T i j hi hj hkj (fun B => Probability.basketHeight s B a base high low ≤ x),
    degreeCutChoices_card_caseB T i j (d i) hi hj hki,
    degreeCutChoices_card_caseB T i j (d j) hi hj hkj]
  have hmi : (cutSet T i j).card - d i = d j := by omega
  have hmj : (cutSet T i j).card - d j = d i := by omega
  rw [hmi, hmj]
  simpa only [s, Probability.basketHeightFraction, Finset.card_powersetCard, Finset.card_erase_of_mem hρ] using
    tagged_subset_fraction s (d j) (d i) (fun B => Probability.basketHeight s B a base high low ≤ x)

theorem cutClassHeightCDF_caseC (T : LabeledTree n) {i j : Fin n} (hij : i ≠ j)
    (d : Fin n → ℕ) (hsum : d i + d j = (cutSet T i j).card)
    (hother : ∀ k, k ≠ i → k ≠ j → d k = T.degree k)
    (hi : cutAnchor T i j i ≠ T.root) (hj : cutAnchor T i j j = T.root) (x : ℕ) :
    cutClassHeightCDF T i j d x =
      Probability.basketHeightFraction ((cutSet T i j).erase (cutAnchor T i j i)) (d i) (d j)
        (fun r => 1 + cutComponentHeight T i j r)
        (max (cutComponentHeight T i j T.root)
          (cutDepth T i j j + 1 + cutComponentHeight T i j (cutAnchor T i j i)))
        (cutDepth T i j j + 1 + cutDepth T i j i) (cutDepth T i j j) x := by
  classical
  let s := (cutSet T i j).erase (cutAnchor T i j i)
  let f := fun S => Probability.basketHeight s S
    (fun r => 1 + cutComponentHeight T i j r)
    (max (cutComponentHeight T i j T.root)
      (cutDepth T i j j + 1 + cutComponentHeight T i j (cutAnchor T i j i)))
    (cutDepth T i j j + 1 + cutDepth T i j i) (cutDepth T i j j)
  have hf (U : LabeledTree n) (hU : cutKey U i j = cutKey T i j) :
      U.height = f (firstChildren U i) := by
    have hp := parent_eq_rebuiltParent T U i j (congrArg Prod.snd hU)
    have hcrit := (cutFiberEquiv T hij ⟨U, hU⟩).property
    change firstChildren U i ⊆ cutSet T i j ∧ _ at hcrit
    have hsub : firstChildren U i ⊆ s :=
      Finset.subset_erase.mpr ⟨hcrit.1, hcrit.2.1.resolve_left hi⟩
    exact height_caseC T U i j _ (congrArg Prod.fst hU) hp hi hj hsub
  rw [cutClassHeightCDF_eq_choices T hij d hsum hother f hf x,
    degreeCutChoices_caseC T i j (d i) hi hj, degreeCutChoices_caseC T i j (d j) hi hj]
  exact tagged_subset_fraction s (d i) (d j) (fun S => f S ≤ x)

theorem basketHeightFraction_cardinal_comm {α : Type*} [DecidableEq α]
    (s : Finset α) (k l : ℕ) (a : α → ℕ) (base high low x : ℕ) :
    Probability.basketHeightFraction s k l a base high low x =
      Probability.basketHeightFraction s l k a base high low x := by
  unfold Probability.basketHeightFraction
  rw [Finset.union_comm]

theorem basket_forced_step {α : Type*} [DecidableEq α]
    (s : Finset α) (a : α → ℕ) (base high low x : ℕ) (hlow : low ≤ high)
    {k m : ℕ} (hkm : m ≤ k) (hm : 1 ≤ m) (hN : s.card + 1 = k + m) :
    Probability.basketHeightFraction s k m a base high low x ≤
      Probability.basketHeightFraction s (k + 1) (m - 1) a base high low x := by
  have hsub : m = s.card + 1 - k := by omega
  have hsub' : m - 1 = s.card + 1 - (k + 1) := by omega
  rw [hsub', hsub]
  exact Probability.eggsBasket_height_pred s a base high low x hlow (by omega) (by omega) (by omega)

/-- Proposition 28 for all three possible positions of the attachment hubs. -/
theorem class_height_step (T : LabeledTree n) {i j : Fin n} (hij : i ≠ j)
    (E D : Fin n → ℕ) (hijdeg : E j ≤ E i) (hm : 1 ≤ E j)
    (hDi : D i = E i + 1) (hDj : D j = E j - 1)
    (hDother : ∀ k, k ≠ i → k ≠ j → D k = E k)
    (hsum : E i + E j = (cutSet T i j).card)
    (hother : ∀ k, k ≠ i → k ≠ j → E k = T.degree k) (x : ℕ) :
    cutClassHeightCDF T i j E x ≤ cutClassHeightCDF T i j D x := by
  have hsumD : D i + D j = (cutSet T i j).card := by omega
  have hotherD : ∀ k, k ≠ i → k ≠ j → D k = T.degree k :=
    fun k hki hkj => (hDother k hki hkj).trans (hother k hki hkj)
  by_cases hi : cutAnchor T i j i = T.root
  · by_cases hj : cutAnchor T i j j = T.root
    · exact class_height_caseA_step T hij E D hijdeg hm hDi hDj hDother hsum hother hi hj x
    · have hρ := (cutAnchor_boundary T i j j).resolve_left hj
      have hN : ((cutSet T i j).erase (cutAnchor T i j j)).card + 1 = E i + E j := by
        rw [Finset.card_erase_of_mem hρ]
        omega
      rw [cutClassHeightCDF_caseB T hij E hsum hother hi hj x,
        cutClassHeightCDF_caseB T hij D hsumD hotherD hi hj x, hDi, hDj,
        basketHeightFraction_cardinal_comm _ (E j) (E i),
        basketHeightFraction_cardinal_comm _ (E j - 1) (E i + 1)]
      exact basket_forced_step _ _ _ _ _ x (by omega) hijdeg hm hN
  · have hj := (cutAnchor_hubs_root T i j).resolve_left hi
    have hρ := (cutAnchor_boundary T i j i).resolve_left hi
    have hN : ((cutSet T i j).erase (cutAnchor T i j i)).card + 1 = E i + E j := by
      rw [Finset.card_erase_of_mem hρ]
      omega
    rw [cutClassHeightCDF_caseC T hij E hsum hother hi hj x,
      cutClassHeightCDF_caseC T hij D hsumD hotherD hi hj x, hDi, hDj]
    exact basket_forced_step _ _ _ _ _ x (by omega) hijdeg hm hN

end CriticalTrees.Optimality
