module

public import CriticalTrees.Optimality.StochasticOrderClasses
public import CriticalTrees.Optimality.StochasticOrderFiberCounts
public import CriticalTrees.Probability.EggsBasket
public import Mathlib.Tactic.Ring

/-! # Corrected class weights for a single skew step -/

@[expose] public section

namespace CriticalTrees.Optimality

variable {n : ℕ}

noncomputable def cutClassFactor (T : LabeledTree n) (i j : Fin n) : ℕ :=
  if cutAnchor T i j i = T.root ∧ cutAnchor T i j j = T.root then 2 else 1

theorem paired_choices_card (T : LabeledTree n) (i j : Fin n) {k m : ℕ}
    (hkm : k + m = (cutSet T i j).card) :
    (degreeCutChoices T i j k).card + (degreeCutChoices T i j m).card =
      cutClassFactor T i j * (cutSet T i j).card.choose k := by
  have hk : k ≤ (cutSet T i j).card := by omega
  have hm : m ≤ (cutSet T i j).card := by omega
  have hsub : (cutSet T i j).card - k = m := by omega
  have hsub' : (cutSet T i j).card - m = k := by omega
  unfold cutClassFactor
  by_cases hi : cutAnchor T i j i = T.root
  · by_cases hj : cutAnchor T i j j = T.root
    · rw [ite_eq_left ⟨hi, hj⟩, degreeCutChoices_card_caseA T i j k hi hj,
        degreeCutChoices_card_caseA T i j m hi hj]
      have hsym := Nat.choose_symm hk
      rw [hsub] at hsym
      rw [hsym]
      omega
    · rw [ite_eq_right (by tauto), degreeCutChoices_card_caseB T i j k hi hj hk,
        degreeCutChoices_card_caseB T i j m hi hj hm, hsub, hsub', Nat.one_mul]
      have hpos : 0 < (cutSet T i j).card := Finset.card_pos.mpr
        ⟨_, (cutAnchor_boundary T i j j).resolve_left hj⟩
      have hh := Probability.choose_pair_pred hpos hk
      rw [hsub] at hh
      exact (Nat.add_comm _ _).trans hh
  · have hj := (cutAnchor_hubs_root T i j).resolve_left hi
    rw [ite_eq_right (by tauto), degreeCutChoices_card_caseC T i j k hi hj,
      degreeCutChoices_card_caseC T i j m hi hj, Nat.one_mul]
    have hpos : 0 < (cutSet T i j).card := Finset.card_pos.mpr
      ⟨_, (cutAnchor_boundary T i j i).resolve_left hi⟩
    have hh := Probability.choose_pair_pred hpos hk
    rwa [hsub] at hh

/-- A class contains `factor / multiplicity` copies of the binomial family.
The two integer factors depend only on the cut forest, never on the degrees. -/
theorem class_degree_card (T : LabeledTree n) {i j : Fin n} (hij : i ≠ j)
    (d : Fin n → ℕ) (hsum : d i + d j = (cutSet T i j).card)
    (hother : ∀ k, k ≠ i → k ≠ j → d k = T.degree k) :
    cutClassMultiplicity T i j *
      ((Law.degreeFinset d).filter (fun U => cutClassKey U i j = cutClassKey T i j)).card =
      cutClassFactor T i j * (cutSet T i j).card.choose (d i) := by
  classical
  rw [cutClass_card_mul]
  have hswap : ((Law.degreeFinset d).filter
      (fun U => cutKey U i j = cutKey (T.relabel (Equiv.swap i j)) i j)).card =
      (orientedDegreeTrees T i j (d ∘ Equiv.swap i j)).card := by
    simpa only [orientedDegreeTrees, Finset.filter_true] using
      oriented_degree_height_card_swap T i j d (fun _ => True)
  change (orientedDegreeTrees T i j d).card + _ = _
  rw [hswap, orientedDegreeTrees_card T hij d hsum hother]
  have hsum' : (d ∘ Equiv.swap i j) i + (d ∘ Equiv.swap i j) j = (cutSet T i j).card := by
    simpa only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, Nat.add_comm] using hsum
  have hother' : ∀ k, k ≠ i → k ≠ j → (d ∘ Equiv.swap i j) k = T.degree k := by
    intro k hki hkj
    simpa only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hki hkj] using hother k hki hkj
  rw [orientedDegreeTrees_card T hij (d ∘ Equiv.swap i j) hsum' hother']
  simpa only [Function.comp_apply, Equiv.swap_apply_left] using paired_choices_card T i j hsum

/-- Proposition 27 in integer counting form for compatible class data. -/
theorem class_count_skew_step (T : LabeledTree n) {i j : Fin n} (hij : i ≠ j)
    (E D : Fin n → ℕ) (hm : 1 ≤ E j)
    (hDi : D i = E i + 1) (hDj : D j = E j - 1)
    (hDother : ∀ k, k ≠ i → k ≠ j → D k = E k)
    (hsum : E i + E j = (cutSet T i j).card)
    (hother : ∀ k, k ≠ i → k ≠ j → E k = T.degree k) :
    (E i + 1) *
      ((Law.degreeFinset D).filter (fun U => cutClassKey U i j = cutClassKey T i j)).card =
    E j * ((Law.degreeFinset E).filter (fun U => cutClassKey U i j = cutClassKey T i j)).card := by
  classical
  have hsumD : D i + D j = (cutSet T i j).card := by omega
  have hotherD : ∀ k, k ≠ i → k ≠ j → D k = T.degree k :=
    fun k hki hkj => (hDother k hki hkj).trans (hother k hki hkj)
  have hE := class_degree_card T hij E hsum hother
  have hD := class_degree_card T hij D hsumD hotherD
  rw [hDi] at hD
  have hchoose := Nat.choose_succ_right_eq (cutSet T i j).card (E i)
  have hsub : (cutSet T i j).card - E i = E j := by omega
  rw [hsub] at hchoose
  have hmul : cutClassMultiplicity T i j *
      ((E i + 1) * ((Law.degreeFinset D).filter
        (fun U => cutClassKey U i j = cutClassKey T i j)).card) =
      cutClassMultiplicity T i j * (E j * ((Law.degreeFinset E).filter
        (fun U => cutClassKey U i j = cutClassKey T i j)).card) := by
    calc
      _ = (E i + 1) * (cutClassMultiplicity T i j * ((Law.degreeFinset D).filter
          (fun U => cutClassKey U i j = cutClassKey T i j)).card) := by ring
      _ = (E i + 1) * (cutClassFactor T i j * (cutSet T i j).card.choose (E i + 1)) := by rw [hD]
      _ = cutClassFactor T i j * ((cutSet T i j).card.choose (E i + 1) * (E i + 1)) := by ring
      _ = cutClassFactor T i j * ((cutSet T i j).card.choose (E i) * E j) := by rw [hchoose]
      _ = E j * (cutClassMultiplicity T i j * ((Law.degreeFinset E).filter
          (fun U => cutClassKey U i j = cutClassKey T i j)).card) := by rw [hE]; ring
      _ = _ := by ring
  have hpos : 0 < cutClassMultiplicity T i j := by
    rcases cutClassMultiplicity_mem T i j with h | h <;> omega
  exact (mul_left_cancel₀ (by omega : cutClassMultiplicity T i j ≠ 0) hmul)

end CriticalTrees.Optimality
