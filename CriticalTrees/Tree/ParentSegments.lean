module

public import CriticalTrees.Tree.ParentAssignmentWord
public import CriticalTrees.Tree.MarkedPath
public import CriticalTrees.Tree.FoataFuchs.AdaptiveCylinder

/-! # Simple parent segments as cylinders with history-determined coordinates -/

@[expose] public section

namespace CriticalTrees.ParentAssignment

variable {n L : ℕ}

def HasAvoidingSegment (P : ParentAssignment n) (a v : Fin n) (L : ℕ) : Prop :=
  (∀ i : Fin L, P.parent^[i.val] v ≠ P.root) ∧
    Function.Injective (fun i : Fin L => P.parent^[i.val] v) ∧
    ∀ i : ℕ, i ≤ L → P.parent^[i] v ≠ a

theorem tree_has_avoiding_segment (T : LabeledTree n) (a : Fin n) (L : ℕ)
    (hheight : 2 * L + 1 < T.height) :
    ∃ v : Fin n, (ofTree T).HasAvoidingSegment a v L := by
  obtain ⟨v, hv, havoid⟩ := T.exists_parent_segment_avoiding a L hheight
  refine ⟨v, ?_, ?_, havoid⟩
  · intro i hi
    have hd := congrArg T.depth hi
    change T.depth (T.parent^[i.val] v) = T.depth T.root at hd
    rw [T.depth_iterate_parent, T.depth_root] at hd
    have := i.isLt
    omega
  · intro i j hij
    have hd := congrArg T.depth hij
    change T.depth (T.parent^[i.val] v) = T.depth (T.parent^[j.val] v) at hd
    rw [T.depth_iterate_parent, T.depth_iterate_parent] at hd
    have := i.isLt
    have := j.isLt
    apply Fin.ext
    omega

def segmentHistory (P : ParentAssignment n) (v : Fin n) (L : ℕ) : Fin L → Fin n :=
  fun i => P.parent^[i.val + 1] v

def sourceOfHistory (v : Fin n) (b : Fin L → Fin n) (i : Fin L) : Fin n :=
  if i.val = 0 then v else b ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

theorem sourceOfHistory_segment (P : ParentAssignment n) (v : Fin n) (i : Fin L) :
    sourceOfHistory v (P.segmentHistory v L) i = P.parent^[i.val] v := by
  by_cases hi : i.val = 0
  · simp [sourceOfHistory, hi]
  · have heq : i.val - 1 + 1 = i.val := by omega
    simp [sourceOfHistory, hi, segmentHistory, heq]

noncomputable def segmentPositions (hn : 2 ≤ n) (r v : Fin n)
    (b : Fin L → Fin n) (i : Fin L) : Fin (n - 1) :=
  if h : sourceOfHistory v b i = r then ⟨0, by omega⟩
  else (nonRootEquiv r).symm ⟨sourceOfHistory v b i, h⟩

theorem segmentPositions_history (hn : 2 ≤ n) (P : ParentAssignment n) (v : Fin n)
    (hroot : ∀ i : Fin L, P.parent^[i.val] v ≠ P.root) (i : Fin L) :
    (nonRootEquiv P.root (segmentPositions hn P.root v (P.segmentHistory v L) i)).val =
      P.parent^[i.val] v := by
  simp [segmentPositions, sourceOfHistory_segment, hroot i]

theorem segmentPositions_injective (hn : 2 ≤ n) (P : ParentAssignment n) (a v : Fin n)
    (h : P.HasAvoidingSegment a v L) :
    Function.Injective (segmentPositions hn P.root v (P.segmentHistory v L)) := by
  intro i j hij
  apply h.2.1
  have heq := congrArg (fun k => (nonRootEquiv P.root k).val) hij
  simpa only [segmentPositions_history hn P v h.1] using heq

theorem parentWord_segmentPositions (hn : 2 ≤ n) (P : ParentAssignment n) (v : Fin n)
    (hroot : ∀ i : Fin L, P.parent^[i.val] v ≠ P.root) (i : Fin L) :
    P.parentWord (segmentPositions hn P.root v (P.segmentHistory v L) i) =
      P.segmentHistory v L i := by
  unfold parentWord
  rw [segmentPositions_history hn P v hroot]
  exact (Function.iterate_succ_apply' P.parent i.val v).symm

open scoped Classical in
noncomputable def avoidingWords (d : Fin n → ℕ) (r a v : Fin n) (L : ℕ) :
    Finset (FoataFuchs.WordSpace d) :=
  Finset.univ.filter fun w => (ofRootFunction r w.val).HasAvoidingSegment a v L

theorem card_avoidingWords_le_prefix (hn : 2 ≤ n) (d : Fin n → ℕ)
    (r a v : Fin n) (hL : L ≤ n - 1) :
    (avoidingWords d r a v L).card ≤
      (Finset.univ.filter (fun w : FoataFuchs.WordSpace d =>
        ∀ i : Fin L, w.val ⟨i.val, Nat.lt_of_lt_of_le i.isLt hL⟩ ≠ a)).card := by
  classical
  apply FoataFuchs.card_le_prefix_avoiding_of_cylinders d hL a (avoidingWords d r a v L)
    (fun w => (ofRootFunction r w.val).segmentHistory v L) (segmentPositions hn r v)
  · intro w hw
    have h := (Finset.mem_filter.mp hw).2
    exact segmentPositions_injective hn _ a v h
  · intro w hw i
    have h := (Finset.mem_filter.mp hw).2
    have heq := parentWord_segmentPositions hn (ofRootFunction r w.val) v h.1 i
    rw [parentWord_ofRootFunction] at heq
    exact heq
  · intro w hw i
    have h := (Finset.mem_filter.mp hw).2
    exact h.2.2 (i.val + 1) (by have := i.isLt; omega)

end CriticalTrees.ParentAssignment
