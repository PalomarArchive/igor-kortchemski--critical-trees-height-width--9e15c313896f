module

public import CriticalTrees.Optimality.StochasticOrderFibers
public import Mathlib.Data.Sym.Sym2

/-! # Swap classes and their exact multiplicity

The cardinality identity applies to every finite set of trees, so the same
multiplicity is used for both degree fibres and for their height events.
-/

@[expose] public section

namespace CriticalTrees.Optimality

variable {n : ℕ}

noncomputable local instance : DecidableEq (LabeledTree n) := Classical.decEq _

theorem cutParents_swap (T : LabeledTree n) (i j v : Fin n) :
    cutParents (T.relabel (Equiv.swap i j)) i j (Equiv.swap i j v) =
      (cutParents T i j v).map (Equiv.swap i j) := by
  unfold cutParents
  rw [LabeledTree.relabel_root, LabeledTree.relabel_parent]
  have hcond :
      (Equiv.swap i j v ≠ Equiv.swap i j T.root ∧
        (Equiv.swap i j (T.parent v) = i ∨ Equiv.swap i j (T.parent v) = j)) ↔
      (v ≠ T.root ∧ (T.parent v = i ∨ T.parent v = j)) := by
    have hneq : Equiv.swap i j v ≠ Equiv.swap i j T.root ↔ v ≠ T.root :=
      ⟨fun h heq => h (congrArg (Equiv.swap i j) heq),
        fun h heq => h ((Equiv.swap i j).injective heq)⟩
    rw [hneq]
    simp only [Equiv.swap_apply_eq_iff,
      Equiv.swap_apply_left, Equiv.swap_apply_right, or_comm]
  by_cases hc : v ≠ T.root ∧ (T.parent v = i ∨ T.parent v = j)
  · rw [ite_eq_left hc, ite_eq_left (hcond.mpr hc)]
    rfl
  · rw [ite_eq_right hc, ite_eq_right (mt hcond.mp hc)]
    rfl

theorem cutKey_swap_congr {T U : LabeledTree n} (i j : Fin n)
    (h : cutKey T i j = cutKey U i j) :
    cutKey (T.relabel (Equiv.swap i j)) i j =
      cutKey (U.relabel (Equiv.swap i j)) i j := by
  have hr : T.root = U.root := congrArg Prod.fst h
  have hf : cutParents T i j = cutParents U i j := congrArg Prod.snd h
  apply Prod.ext
  · exact congrArg (Equiv.swap i j) hr
  · funext v
    obtain ⟨w, rfl⟩ := (Equiv.swap i j).surjective v
    change cutParents (T.relabel (Equiv.swap i j)) i j (Equiv.swap i j w) =
      cutParents (U.relabel (Equiv.swap i j)) i j (Equiv.swap i j w)
    rw [cutParents_swap, cutParents_swap, hf]

@[simp] theorem relabel_swap_twice (T : LabeledTree n) (i j : Fin n) :
    (T.relabel (Equiv.swap i j)).relabel (Equiv.swap i j) = T := by
  simpa only [Equiv.symm_swap] using T.relabel_symm_relabel (Equiv.swap i j)

/-- The unordered pair of the two oriented cut keys. -/
def cutClassKey (T : LabeledTree n) (i j : Fin n) :
    Sym2 (Fin n × (Fin n → Option (Fin n))) :=
  Sym2.mk (cutKey T i j) (cutKey (T.relabel (Equiv.swap i j)) i j)

theorem cutClassKey_eq_iff (T U : LabeledTree n) (i j : Fin n) :
    cutClassKey U i j = cutClassKey T i j ↔
      cutKey U i j = cutKey T i j ∨
      cutKey U i j = cutKey (T.relabel (Equiv.swap i j)) i j := by
  unfold cutClassKey
  rw [Sym2.eq_iff]
  constructor
  · exact fun h => h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  · rintro (h | h)
    · exact Or.inl ⟨h, cutKey_swap_congr i j h⟩
    · exact Or.inr ⟨h, by simpa only [relabel_swap_twice] using cutKey_swap_congr i j h⟩

/-- Multiplicity of the two oriented descriptions of a class. -/
def cutClassMultiplicity (T : LabeledTree n) (i j : Fin n) : ℕ :=
  if cutKey T i j = cutKey (T.relabel (Equiv.swap i j)) i j then 2 else 1

theorem cutClassMultiplicity_mem (T : LabeledTree n) (i j : Fin n) :
    cutClassMultiplicity T i j = 1 ∨ cutClassMultiplicity T i j = 2 := by
  unfold cutClassMultiplicity
  split <;> simp

theorem cutClass_filter_eq_union (s : Finset (LabeledTree n)) (T : LabeledTree n)
    (i j : Fin n) :
    s.filter (fun U => cutClassKey U i j = cutClassKey T i j) =
      s.filter (fun U => cutKey U i j = cutKey T i j) ∪
      s.filter (fun U => cutKey U i j = cutKey (T.relabel (Equiv.swap i j)) i j) := by
  classical
  ext U
  simp only [Finset.mem_filter, Finset.mem_union, cutClassKey_eq_iff]
  exact and_or_left

/-- The corrected class-count identity, uniform in the chosen finite set.
In particular, it applies with the same multiplicity to all degree and height
fibres, including swap-invariant cuts. -/
theorem cutClass_card_mul (s : Finset (LabeledTree n)) (T : LabeledTree n)
    (i j : Fin n) :
    cutClassMultiplicity T i j *
      (s.filter (fun U => cutClassKey U i j = cutClassKey T i j)).card =
      (s.filter (fun U => cutKey U i j = cutKey T i j)).card +
      (s.filter (fun U => cutKey U i j = cutKey (T.relabel (Equiv.swap i j)) i j)).card := by
  classical
  rw [cutClass_filter_eq_union]
  unfold cutClassMultiplicity
  split_ifs with h
  · rw [h, Finset.union_self]
    omega
  · have hd : Disjoint (s.filter (fun U => cutKey U i j = cutKey T i j))
        (s.filter (fun U => cutKey U i j = cutKey (T.relabel (Equiv.swap i j)) i j)) := by
      apply Finset.disjoint_left.mpr
      intro U hU hU'
      exact h ((Finset.mem_filter.mp hU).2.symm.trans (Finset.mem_filter.mp hU').2)
    rw [Finset.card_union_of_disjoint hd, Nat.one_mul]

theorem degree_swap_iff (U : LabeledTree n) (d : Fin n → ℕ) (i j : Fin n) :
    (U.relabel (Equiv.swap i j)).degree = d ∘ Equiv.swap i j ↔ U.degree = d := by
  constructor
  · intro h
    funext v
    have hv := congrFun h (Equiv.swap i j v)
    simpa only [Function.comp_apply, Equiv.swap_apply_self, LabeledTree.degree_relabel] using hv
  · intro h
    funext v
    simpa only [Function.comp_apply, Equiv.swap_apply_self, h] using
      U.degree_relabel (Equiv.swap i j) (Equiv.swap i j v)

theorem cutKey_swap_iff (T U : LabeledTree n) (i j : Fin n) :
    cutKey (U.relabel (Equiv.swap i j)) i j = cutKey T i j ↔
      cutKey U i j = cutKey (T.relabel (Equiv.swap i j)) i j := by
  constructor <;> intro h
  · simpa only [relabel_swap_twice] using cutKey_swap_congr i j h
  · simpa only [relabel_swap_twice] using cutKey_swap_congr i j h

/-- Transfer the swapped oriented fibre back to the original forest. -/
theorem oriented_degree_height_card_swap (T : LabeledTree n) (i j : Fin n)
    (d : Fin n → ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (((Law.degreeFinset d).filter
      (fun U => cutKey U i j = cutKey (T.relabel (Equiv.swap i j)) i j)).filter
        (fun U => p U.height)).card =
    (((Law.degreeFinset (d ∘ Equiv.swap i j)).filter
      (fun U => cutKey U i j = cutKey T i j)).filter (fun U => p U.height)).card := by
  classical
  apply Finset.card_bijective (LabeledTree.relabelEquiv (Equiv.swap i j))
    (LabeledTree.relabelEquiv (Equiv.swap i j)).bijective
  intro U
  simp only [Finset.mem_filter, Law.degreeFinset, Finset.mem_univ, true_and]
  change ((U.degree = d ∧ cutKey U i j = cutKey (T.relabel (Equiv.swap i j)) i j) ∧ p U.height) ↔
    (((U.relabel (Equiv.swap i j)).degree = d ∘ Equiv.swap i j ∧
      cutKey (U.relabel (Equiv.swap i j)) i j = cutKey T i j) ∧
      p (U.relabel (Equiv.swap i j)).height)
  rw [degree_swap_iff, cutKey_swap_iff, LabeledTree.height_relabel]

end CriticalTrees.Optimality
