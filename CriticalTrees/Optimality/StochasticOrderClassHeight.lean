module

public import CriticalTrees.Optimality.StochasticOrderClassCounts
public import CriticalTrees.Optimality.StochasticOrderHeight

/-! # Height-event transport through the corrected class parametrization -/

@[expose] public section

namespace CriticalTrees.Optimality

variable {n : ℕ}

theorem orientedDegreeTrees_height_card (T : LabeledTree n) {i j : Fin n}
    (hij : i ≠ j) (d : Fin n → ℕ)
    (hsum : d i + d j = (cutSet T i j).card)
    (hother : ∀ k, k ≠ i → k ≠ j → d k = T.degree k)
    (f : Finset (Fin n) → ℕ)
    (hf : ∀ U : LabeledTree n, cutKey U i j = cutKey T i j → U.height = f (firstChildren U i))
    (x : ℕ) :
    ((orientedDegreeTrees T i j d).filter (fun U => U.height ≤ x)).card =
      ((degreeCutChoices T i j (d i)).filter (fun S => f S ≤ x)).card := by
  classical
  have heq : (orientedDegreeTrees T i j d).filter (fun U => U.height ≤ x) =
      (orientedDegreeTrees T i j d).filter (fun U => f (firstChildren U i) ≤ x) := by
    apply Finset.filter_congr
    intro U hU
    rw [hf U ((mem_orientedDegreeTrees T U i j d).mp hU).2]
  rw [heq]
  exact orientedDegreeTrees_card_filter T hij d hsum hother (fun S => f S ≤ x)

/-- The corrected class multiplicity applies unchanged to height events. -/
theorem class_height_event_card (T : LabeledTree n) {i j : Fin n} (hij : i ≠ j)
    (d : Fin n → ℕ) (hsum : d i + d j = (cutSet T i j).card)
    (hother : ∀ k, k ≠ i → k ≠ j → d k = T.degree k)
    (f : Finset (Fin n) → ℕ)
    (hf : ∀ U : LabeledTree n, cutKey U i j = cutKey T i j → U.height = f (firstChildren U i))
    (x : ℕ) :
    cutClassMultiplicity T i j *
      (((Law.degreeFinset d).filter (fun U => U.height ≤ x)).filter
        (fun U => cutClassKey U i j = cutClassKey T i j)).card =
      ((degreeCutChoices T i j (d i)).filter (fun S => f S ≤ x)).card +
      ((degreeCutChoices T i j (d j)).filter (fun S => f S ≤ x)).card := by
  classical
  rw [cutClass_card_mul]
  have hsum' : (d ∘ Equiv.swap i j) i + (d ∘ Equiv.swap i j) j = (cutSet T i j).card := by
    simpa only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, Nat.add_comm] using hsum
  have hother' : ∀ k, k ≠ i → k ≠ j → (d ∘ Equiv.swap i j) k = T.degree k := by
    intro k hki hkj
    simpa only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hki hkj] using hother k hki hkj
  have hfirst : (((Law.degreeFinset d).filter (fun U => U.height ≤ x)).filter
      (fun U => cutKey U i j = cutKey T i j)).card =
      ((degreeCutChoices T i j (d i)).filter (fun S => f S ≤ x)).card := by
    rw [Finset.filter_comm]
    exact orientedDegreeTrees_height_card T hij d hsum hother f hf x
  rw [hfirst]
  congr 1
  rw [Finset.filter_comm, oriented_degree_height_card_swap T i j d (fun h => h ≤ x)]
  simpa only [orientedDegreeTrees, Function.comp_apply, Equiv.swap_apply_left] using
    orientedDegreeTrees_height_card T hij (d ∘ Equiv.swap i j) hsum' hother' f hf x

noncomputable def cutClassHeightCDF (T : LabeledTree n) (i j : Fin n)
    (d : Fin n → ℕ) (x : ℕ) : ℝ :=
  ((((Law.degreeFinset d).filter (fun U => U.height ≤ x)).filter
      (fun U => cutClassKey U i j = cutClassKey T i j)).card : ℝ) /
    (((Law.degreeFinset d).filter (fun U => cutClassKey U i j = cutClassKey T i j)).card : ℝ)

/-- A class CDF is the event fraction of the two tagged admissible subset
families. All multiplicity factors cancel, including swap-invariant forests. -/
theorem cutClassHeightCDF_eq_choices (T : LabeledTree n) {i j : Fin n} (hij : i ≠ j)
    (d : Fin n → ℕ) (hsum : d i + d j = (cutSet T i j).card)
    (hother : ∀ k, k ≠ i → k ≠ j → d k = T.degree k)
    (f : Finset (Fin n) → ℕ)
    (hf : ∀ U : LabeledTree n, cutKey U i j = cutKey T i j → U.height = f (firstChildren U i))
    (x : ℕ) :
    cutClassHeightCDF T i j d x =
      ((((degreeCutChoices T i j (d i)).filter (fun S => f S ≤ x)).card : ℝ) +
        ((degreeCutChoices T i j (d j)).filter (fun S => f S ≤ x)).card) /
      ((degreeCutChoices T i j (d i)).card + (degreeCutChoices T i j (d j)).card) := by
  classical
  have hnum := class_height_event_card T hij d hsum hother f hf x
  have hden := (class_degree_card T hij d hsum hother).trans (paired_choices_card T i j hsum).symm
  have hnumR : (cutClassMultiplicity T i j : ℝ) *
      (((Law.degreeFinset d).filter (fun U => U.height ≤ x)).filter
        (fun U => cutClassKey U i j = cutClassKey T i j)).card =
      (((degreeCutChoices T i j (d i)).filter (fun S => f S ≤ x)).card : ℝ) +
        ((degreeCutChoices T i j (d j)).filter (fun S => f S ≤ x)).card := by exact_mod_cast hnum
  have hdenR : (cutClassMultiplicity T i j : ℝ) *
      ((Law.degreeFinset d).filter (fun U => cutClassKey U i j = cutClassKey T i j)).card =
      ((degreeCutChoices T i j (d i)).card : ℝ) + (degreeCutChoices T i j (d j)).card := by exact_mod_cast hden
  have hne : (cutClassMultiplicity T i j : ℝ) ≠ 0 := by
    rcases cutClassMultiplicity_mem T i j with h | h <;> simp [h]
  unfold cutClassHeightCDF
  rw [← mul_div_mul_left _ _ hne, hnumR, hdenR]

end CriticalTrees.Optimality
