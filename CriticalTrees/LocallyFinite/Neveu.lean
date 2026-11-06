module

public import CriticalTrees.LocallyFinite.Basic

/-!
# Neveu vertex sets

The canonical offspring-field carrier satisfies the prefix and consecutive-child
axioms of the paper's positive-index address model, including root and leaves.
-/

@[expose] public section
namespace CriticalTrees.LocallyFinite

/-- A child address is present exactly when its parent is present and its positive
child index does not exceed the number of children at that parent. -/
theorem present_append_singleton_iff (T : Tree) (u : Address) (j : ℕ) :
    Present T (u ++ [j]) ↔ Present T u ∧ 1 ≤ j ∧ j ≤ T.val u := by
  induction u generalizing T with
  | nil => simp [degree]
  | cons i u ih =>
    simp only [List.cons_append, present_cons, ih, child_offspring]
    tauto

/-- Every prefix of an existing vertex is an existing vertex. -/
theorem present_prefix {T : Tree} {u v : Address} (h : Present T (u ++ v)) :
    Present T u := by
  induction v using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton v j ih =>
    rw [← List.append_assoc, present_append_singleton_iff] at h
    exact ih h.1

/-- The vertex set of a canonical offspring field has the paper's Neveu axioms. -/
theorem vertexSet_neveu (T : Tree) :
    Present T [] ∧
    (∀ u v, Present T (u ++ v) → Present T u) ∧
    (∀ u, Present T u → ∀ j, Present T (u ++ [j]) ↔ 1 ≤ j ∧ j ≤ T.val u) := by
  refine ⟨present_nil T, fun _ _ h => present_prefix h, ?_⟩
  intro u hu j
  simp [present_append_singleton_iff, hu]

end CriticalTrees.LocallyFinite
