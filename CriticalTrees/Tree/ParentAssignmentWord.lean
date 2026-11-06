module

public import CriticalTrees.Tree.ParentAssignment
public import CriticalTrees.Tree.FoataFuchs.Word
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Parent assignments as a root together with a fixed-multiplicity word -/

@[expose] public section

namespace CriticalTrees.ParentAssignment

variable {n : ℕ}

/-- An arbitrary fixed enumeration of the labels other than the root. -/
noncomputable def nonRootEquiv (r : Fin n) :
    Fin (n - 1) ≃ {v : Fin n // v ≠ r} := by
  classical
  have hc : Fintype.card {v : Fin n // v ≠ r} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  exact (Fintype.equivFinOfCardEq hc).symm

noncomputable def parentWord (P : ParentAssignment n) : Fin (n - 1) → Fin n :=
  fun k => P.parent (nonRootEquiv P.root k).val

/-- Each nonroot label appears once in the enumeration, so its parent value
contributes once to the corresponding degree fibre. -/
theorem parentWord_count (P : ParentAssignment n) (v : Fin n) :
    (Finset.univ.filter (fun k : Fin (n - 1) => P.parentWord k = v)).card = P.degree v := by
  classical
  unfold degree
  apply Finset.card_bij (fun k _ => (nonRootEquiv P.root k).val)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨(nonRootEquiv P.root k).property, hk⟩
  · intro k hk l hl hval
    apply (nonRootEquiv P.root).injective
    exact Subtype.ext hval
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    let u' : {u : Fin n // u ≠ P.root} := ⟨u, hu.1⟩
    refine ⟨(nonRootEquiv P.root).symm u', ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change P.parent ((nonRootEquiv P.root) ((nonRootEquiv P.root).symm u')).val = v
      rw [Equiv.apply_symm_apply]
      exact hu.2
    · rw [Equiv.apply_symm_apply]

/-- A root word specifies every parent except the root's forced self-parent. -/
noncomputable def ofRootFunction (r : Fin n) (w : Fin (n - 1) → Fin n) : ParentAssignment n where
  root := r
  parent v := if h : v = r then r else w ((nonRootEquiv r).symm ⟨v, h⟩)
  parent_root := by simp

theorem parentWord_ofRootFunction (r : Fin n) (w : Fin (n - 1) → Fin n) :
    (ofRootFunction r w).parentWord = w := by
  funext k
  change (ofRootFunction r w).parent (nonRootEquiv r k).val = w k
  simp [ofRootFunction, (nonRootEquiv r k).property]

theorem ofRootFunction_parentWord (P : ParentAssignment n) :
    ofRootFunction P.root P.parentWord = P := by
  apply ParentAssignment.ext (s := ofRootFunction P.root P.parentWord) (t := P) rfl
  funext v
  by_cases hv : v = P.root
  · simp [ofRootFunction, hv, P.parent_root]
  · simp [ofRootFunction, parentWord, hv]

theorem ofRootFunction_degree (d : Fin n → ℕ) (r : Fin n) (w : FoataFuchs.WordSpace d) :
    (ofRootFunction r w.val).degree = d := by
  funext v
  calc
    _ = (Finset.univ.filter (fun k : Fin (n - 1) =>
        (ofRootFunction r w.val).parentWord k = v)).card :=
      (parentWord_count (ofRootFunction r w.val) v).symm
    _ = (Finset.univ.filter (fun k : Fin (n - 1) => w.val k = v)).card := by
      rw [parentWord_ofRootFunction]
    _ = d v := w.property v

noncomputable def degreeWord {d : Fin n → ℕ} (P : DegreeSpace d) : FoataFuchs.WordSpace d :=
  ⟨P.val.parentWord, fun v => (parentWord_count P.val v).trans (congrFun P.property v)⟩

noncomputable def degreeSpaceEquivRootWord (d : Fin n → ℕ) :
    DegreeSpace d ≃ (Fin n × FoataFuchs.WordSpace d) where
  toFun P := (P.val.root, degreeWord P)
  invFun q := ⟨ofRootFunction q.1 q.2.val, ofRootFunction_degree d q.1 q.2⟩
  left_inv P := by
    apply Subtype.ext
    exact ofRootFunction_parentWord P.val
  right_inv q := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact parentWord_ofRootFunction q.1 q.2.val

theorem cardDegreeSpace (d : Fin n → ℕ) :
    Nat.card (DegreeSpace d) = n * Nat.card (FoataFuchs.WordSpace d) := by
  rw [Nat.card_congr (degreeSpaceEquivRootWord d), Nat.card_prod, Nat.card_fin]

end CriticalTrees.ParentAssignment
