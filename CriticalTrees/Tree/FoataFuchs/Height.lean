module

public import CriticalTrees.Tree.FoataFuchs.DecodeTree

/-!
# Height consequences of the Foata--Fuchs attachment rule

These deterministic statements take an existing `Decodes` tree. The concrete
decoder supplies this predicate via `DecodeConstruction.decode_decodes`. The repeat-free
condition is always global: each position in the block is a first occurrence
in the whole preceding word.
-/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ} {d : Fin n → ℕ}

/-- A globally new next word label is attached below the current label. -/
theorem firstOccurrence_next_edge (_hd : ValidDegree d) (w : WordSpace d)
    (T : LabeledTree n) (hT : Decodes w T) (k j : Fin (n - 1))
    (hnext : j.val = k.val + 1) (hnew : ¬ IsRepeat w.val j) :
    T.parent (w.val j) = w.val k ∧ w.val j ≠ T.root := by
  have hk : k.val + 1 < n - 1 := by omega
  have hfin : (⟨k.val + 1, hk⟩ : Fin (n - 1)) = j :=
    Fin.ext hnext.symm
  have hpos : nextPosition? k = some j := by
    simp [nextPosition?, hk, hfin]
  have htarget : stepTarget d w.val k = some (w.val j) := by
    unfold stepTarget
    rw [hpos]
    simp [hnew]
  rcases hT.2.2 k (w.val j) htarget with ⟨hroot, hparent⟩
  exact ⟨hparent, hroot⟩

/-- A consecutive block of global first occurrences increases depth by exactly
the number of steps in the block. The initial label itself need not be new. -/
theorem firstOccurrence_block_depth (hd : ValidDegree d) (w : WordSpace d)
    (T : LabeledTree n) (hT : Decodes w T) (k : Fin (n - 1)) (L : ℕ)
    (hend : k.val + L < n - 1)
    (hnew : ∀ j : Fin (n - 1), k.val < j.val → j.val ≤ k.val + L →
      ¬ IsRepeat w.val j) :
    T.depth (w.val ⟨k.val + L, hend⟩) = T.depth (w.val k) + L := by
  revert hend hnew
  induction L with
  | zero =>
      intro hend hnew
      simp
  | succ L ih =>
      intro hend hnew
      have hendPrev : k.val + L < n - 1 := by omega
      have hnewPrev : ∀ j : Fin (n - 1), k.val < j.val → j.val ≤ k.val + L →
          ¬ IsRepeat w.val j := by
        intro j hj₁ hj₂
        exact hnew j hj₁ (by omega)
      let prev : Fin (n - 1) := ⟨k.val + L, hendPrev⟩
      let curr : Fin (n - 1) := ⟨k.val + (L + 1), hend⟩
      have hnewCurr : ¬ IsRepeat w.val curr := by
        apply hnew curr
        · simp [curr]
        · simp [curr]
      have hnext : curr.val = prev.val + 1 := by
        simp [curr, prev]
        omega
      have hedge := firstOccurrence_next_edge hd w T hT prev curr hnext hnewCurr
      have hdepth := T.depth_eq_parent_add_one (w.val curr) hedge.2
      calc
        T.depth (w.val curr) = T.depth (T.parent (w.val curr)) + 1 := hdepth
        _ = T.depth (w.val prev) + 1 := by rw [hedge.1]
        _ = T.depth (w.val k) + L + 1 := by rw [ih hendPrev hnewPrev]
        _ = T.depth (w.val k) + (L + 1) := by omega

/-- Any repeat-free block of `L` later positions gives at least `L` edges,
and therefore height at least `L`. -/
theorem firstOccurrence_block_height (hd : ValidDegree d) (w : WordSpace d)
    (T : LabeledTree n) (hT : Decodes w T) (k : Fin (n - 1)) (L : ℕ)
    (hend : k.val + L < n - 1)
    (hnew : ∀ j : Fin (n - 1), k.val < j.val → j.val ≤ k.val + L →
      ¬ IsRepeat w.val j) :
    L ≤ T.height := by
  have hdepth := firstOccurrence_block_depth hd w T hT k L hend hnew
  calc
    L ≤ T.depth (w.val ⟨k.val + L, hend⟩) := by rw [hdepth]; omega
    _ ≤ T.height := T.depth_le_height _

/-- A complete repeat-free word segment followed by a repeat cut forms a path
to its terminal leaf, with one edge for each word entry in the segment. -/
theorem terminal_path_height_bound (hd : ValidDegree d) (w : WordSpace d)
    (T : LabeledTree n) (hT : Decodes w T) (a b : Fin (n - 1)) (hab : a ≤ b)
    (hnew : ∀ j : Fin (n - 1), a.val < j.val → j.val ≤ b.val →
      ¬ IsRepeat w.val j)
    (hcut : ¬ NextIsNew w.val b) :
    b.val + 1 - a.val ≤ T.height := by
  let L := b.val - a.val
  have hend : a.val + L < n - 1 := by dsimp [L]; omega
  have hnewBlock : ∀ j : Fin (n - 1), a.val < j.val → j.val ≤ a.val + L →
      ¬ IsRepeat w.val j := by
    intro j hleft hright
    apply hnew j hleft
    dsimp [L] at hright ⊢
    omega
  have hindex : (⟨a.val + L, hend⟩ : Fin (n - 1)) = b := by
    apply Fin.ext
    dsimp [L]
    omega
  have hwordDepth := firstOccurrence_block_depth hd w T hT a L hend hnewBlock
  rw [hindex] at hwordDepth
  have hterminal : stepTarget d w.val b = nextLeaf? d w.val b := by
    unfold stepTarget
    cases hpos : nextPosition? b with
    | none => rfl
    | some j =>
        have hrepeat : IsRepeat w.val j := by
          by_contra hnot
          exact hcut (by simpa [NextIsNew, hpos] using hnot)
        simp [hrepeat]
  obtain ⟨leaf, htotal⟩ := stepTarget_total d hd w b
  have _hleafTerminal : nextLeaf? d w.val b = some leaf := by
    rw [← hterminal]
    exact htotal
  obtain ⟨hleafRoot, hleafParent⟩ := hT.2.2 b leaf htotal
  have hleafDepth := T.depth_eq_parent_add_one leaf hleafRoot
  rw [hleafParent] at hleafDepth
  calc
    b.val + 1 - a.val = L + 1 := by dsimp [L]; omega
    _ ≤ T.depth leaf := by rw [hleafDepth, hwordDepth]; omega
    _ ≤ T.height := T.depth_le_height leaf

end CriticalTrees.FoataFuchs

