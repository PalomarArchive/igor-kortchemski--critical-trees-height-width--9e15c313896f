module

public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finite rooted labelled trees

Labels are `Fin n`, with no order on the children. The parent of the root is
artificially the root itself; this one self-edge is excluded from offspring
degrees. Every other vertex reaches the root under parent iteration. Depth
is the first hitting index of that iteration, and height is its finite maximum.

This is the carrier used for the rooted nonplane labelled trees in
`cauchy_revision.tex`, Section 4.3. Plane forgetting, conditional uniformity,
and the Foata–Fuchs constructions are separate results.
-/

@[expose] public section

open scoped BigOperators

namespace CriticalTrees

/-- A rooted nonplane tree on the distinct labels `Fin n`. -/
structure LabeledTree (n : ℕ) where
  root : Fin n
  parent : Fin n → Fin n
  parent_root : parent root = root
  reachesRoot : ∀ v : Fin n, ∃ k : ℕ, parent^[k] v = root

namespace LabeledTree

variable {n : ℕ}

@[ext] theorem ext {s t : LabeledTree n} (hroot : s.root = t.root)
    (hparent : s.parent = t.parent) : s = t := by
  cases s
  cases t
  cases hroot
  cases hparent
  rfl

instance : Finite (LabeledTree n) :=
  Finite.of_injective (fun t : LabeledTree n => (t.root, t.parent)) (by
    intro s t h
    exact ext (congrArg Prod.fst h) (congrArg Prod.snd h))

instance : IsEmpty (LabeledTree 0) := ⟨fun t => Fin.elim0 t.root⟩

/-- A tree always has at least its root. -/
theorem size_pos (t : LabeledTree n) : 0 < n :=
  Nat.zero_lt_of_lt t.root.isLt

/-- First parent-iteration index at which the root is reached. -/
noncomputable def depth (t : LabeledTree n) (v : Fin n) : ℕ :=
  Nat.find (t.reachesRoot v)

/-- Number of children; the artificial self-parent edge at the root is omitted. -/
def degree (t : LabeledTree n) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun w => w ≠ t.root ∧ t.parent w = v)).card

/-- Largest number of edges between the root and a vertex. -/
noncomputable def height (t : LabeledTree n) : ℕ :=
  Finset.univ.sup t.depth

theorem iterate_depth (t : LabeledTree n) (v : Fin n) :
    t.parent^[t.depth v] v = t.root :=
  Nat.find_spec (t.reachesRoot v)

theorem depth_le_of_iterate_eq_root (t : LabeledTree n) (v : Fin n) {k : ℕ}
    (hk : t.parent^[k] v = t.root) : t.depth v ≤ k :=
  Nat.find_min' (t.reachesRoot v) hk

@[simp] theorem depth_eq_zero_iff (t : LabeledTree n) (v : Fin n) :
    t.depth v = 0 ↔ v = t.root := by
  simp only [depth, Nat.find_eq_zero, Function.iterate_zero_apply]

@[simp] theorem depth_root (t : LabeledTree n) : t.depth t.root = 0 :=
  (t.depth_eq_zero_iff t.root).mpr rfl

theorem depth_pos_iff (t : LabeledTree n) (v : Fin n) :
    0 < t.depth v ↔ v ≠ t.root := by
  rw [Nat.pos_iff_ne_zero, ne_eq, t.depth_eq_zero_iff]

/-- Removing the first edge from a nonroot's parent chain removes one depth. -/
theorem depth_eq_parent_add_one (t : LabeledTree n) (v : Fin n)
    (hv : v ≠ t.root) : t.depth v = t.depth (t.parent v) + 1 := by
  have hupper : t.depth v ≤ t.depth (t.parent v) + 1 :=
    t.depth_le_of_iterate_eq_root v (by
      simpa only [Function.iterate_succ_apply] using t.iterate_depth (t.parent v))
  have hpos := (t.depth_pos_iff v).mpr hv
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hhit : t.parent^[k] (t.parent v) = t.root := by
    simpa only [hk, Function.iterate_succ_apply] using t.iterate_depth v
  have hlower := t.depth_le_of_iterate_eq_root (t.parent v) hhit
  omega

@[simp] theorem depth_parent (t : LabeledTree n) (v : Fin n) :
    t.depth (t.parent v) = t.depth v - 1 := by
  by_cases hv : v = t.root
  · simp [hv, t.parent_root]
  · have h := t.depth_eq_parent_add_one v hv
    omega

/-- Iterating parent subtracts the number of traversed edges, with zero at root. -/
theorem depth_iterate_parent (t : LabeledTree n) (v : Fin n) (k : ℕ) :
    t.depth (t.parent^[k] v) = t.depth v - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', depth_parent, ih]
    omega

theorem parent_ne_self (t : LabeledTree n) (v : Fin n) (hv : v ≠ t.root) :
    t.parent v ≠ v := by
  intro h
  have hd := t.depth_eq_parent_add_one v hv
  rw [h] at hd
  omega

/-- Distinct depths before the first hit give distinct vertices. -/
theorem injective_parent_chain (t : LabeledTree n) (v : Fin n) :
    Function.Injective (fun k : Fin (t.depth v + 1) => t.parent^[k.val] v) := by
  intro i j hij
  have hdepth := congrArg t.depth hij
  simp only [depth_iterate_parent] at hdepth
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  omega

/-- A root path has at most `n-1` edges. -/
theorem depth_lt_size (t : LabeledTree n) (v : Fin n) : t.depth v < n := by
  have hcard := Fintype.card_le_of_injective
    (fun k : Fin (t.depth v + 1) => t.parent^[k.val] v) (t.injective_parent_chain v)
  simpa only [Fintype.card_fin, Nat.add_one_le_iff] using hcard

theorem depth_le_height (t : LabeledTree n) (v : Fin n) :
    t.depth v ≤ t.height :=
  Finset.le_sup (Finset.mem_univ v)

theorem height_lt_size (t : LabeledTree n) : t.height < n := by
  apply (Finset.sup_lt_iff t.size_pos).mpr
  intro v _
  exact t.depth_lt_size v

/-- Every nonroot contributes to exactly one offspring-degree fibre. -/
theorem sum_degree_add_one (t : LabeledTree n) :
    (∑ v : Fin n, t.degree v) + 1 = n := by
  have hfiber := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin n)).erase t.root)
    (t := (Finset.univ : Finset (Fin n))) (f := t.parent)
    (by intro v _; exact Finset.mem_univ (t.parent v))
  have hfilter (v : Fin n) :
      ((Finset.univ.erase t.root).filter (fun w => t.parent w = v)) =
        Finset.univ.filter (fun w => w ≠ t.root ∧ t.parent w = v) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
  simp_rw [hfilter] at hfiber
  change (∑ v : Fin n,
    (Finset.univ.filter (fun w => w ≠ t.root ∧ t.parent w = v)).card) + 1 = n
  rw [← hfiber, Finset.card_erase_add_one (Finset.mem_univ t.root)]
  simp

/-- The unique labelled singleton, including its artificial root parent. -/
def singleton : LabeledTree 1 where
  root := 0
  parent := id
  parent_root := rfl
  reachesRoot v := ⟨0, Subsingleton.elim v 0⟩

instance : Subsingleton (LabeledTree 1) where
  allEq s t := ext (Subsingleton.elim s.root t.root) (Subsingleton.elim s.parent t.parent)

instance : Unique (LabeledTree 1) where
  default := singleton
  uniq _ := Subsingleton.elim _ _

@[simp] theorem depth_one (t : LabeledTree 1) (v : Fin 1) : t.depth v = 0 :=
  (t.depth_eq_zero_iff v).mpr (Subsingleton.elim _ _)

@[simp] theorem degree_one (t : LabeledTree 1) (v : Fin 1) : t.degree v = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  exact (Finset.mem_filter.mp hw).2.1 (Subsingleton.elim w t.root)

@[simp] theorem height_one (t : LabeledTree 1) : t.height = 0 := by
  simp [height]

/-- Parent iteration commutes with a change of labels. -/
theorem iterate_conjugate (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin n)
    (k : ℕ) (v : Fin n) :
    (fun w => σ (f (σ.symm w)))^[k] v = σ (f^[k] (σ.symm v)) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]
    simp

/-- Change labels by conjugating the parent function. No child order is introduced. -/
def relabel (t : LabeledTree n) (σ : Equiv.Perm (Fin n)) : LabeledTree n where
  root := σ t.root
  parent v := σ (t.parent (σ.symm v))
  parent_root := by simp [t.parent_root]
  reachesRoot v := by
    obtain ⟨k, hk⟩ := t.reachesRoot (σ.symm v)
    exact ⟨k, by rw [iterate_conjugate, hk]⟩

@[simp] theorem relabel_root (t : LabeledTree n) (σ : Equiv.Perm (Fin n)) :
    (t.relabel σ).root = σ t.root := rfl

@[simp] theorem relabel_parent (t : LabeledTree n) (σ : Equiv.Perm (Fin n))
    (v : Fin n) : (t.relabel σ).parent (σ v) = σ (t.parent v) := by
  simp [relabel]

theorem relabel_parent_iterate (t : LabeledTree n) (σ : Equiv.Perm (Fin n))
    (k : ℕ) (v : Fin n) :
    (t.relabel σ).parent^[k] (σ v) = σ (t.parent^[k] v) := by
  change (fun w => σ (t.parent (σ.symm w)))^[k] (σ v) = _
  rw [iterate_conjugate]
  simp

@[simp] theorem relabel_refl (t : LabeledTree n) :
    t.relabel (Equiv.refl (Fin n)) = t := by
  apply ext
  · rfl
  · rfl

theorem relabel_relabel (t : LabeledTree n) (σ τ : Equiv.Perm (Fin n)) :
    (t.relabel σ).relabel τ = t.relabel (σ.trans τ) := by
  apply ext
  · rfl
  · rfl

@[simp] theorem relabel_symm_relabel (t : LabeledTree n) (σ : Equiv.Perm (Fin n)) :
    (t.relabel σ).relabel σ.symm = t := by
  apply ext
  · simp
  · funext v
    simp [relabel]

/-- A permutation gives a bijection of all rooted labelled trees. -/
def relabelEquiv (σ : Equiv.Perm (Fin n)) : LabeledTree n ≃ LabeledTree n where
  toFun t := t.relabel σ
  invFun t := t.relabel σ.symm
  left_inv t := t.relabel_symm_relabel σ
  right_inv t := by simpa using t.relabel_symm_relabel σ.symm

/-- A change of labels preserves the first hitting time, not only reachability. -/
@[simp] theorem depth_relabel (t : LabeledTree n) (σ : Equiv.Perm (Fin n))
    (v : Fin n) : (t.relabel σ).depth (σ v) = t.depth v := by
  apply Nat.le_antisymm
  · apply (t.relabel σ).depth_le_of_iterate_eq_root (σ v)
    rw [relabel_parent_iterate, iterate_depth, relabel_root]
  · apply t.depth_le_of_iterate_eq_root v
    have hhit := (t.relabel σ).iterate_depth (σ v)
    rw [relabel_parent_iterate, relabel_root] at hhit
    exact σ.injective hhit

/-- Relabelling bijects the actual child fibres and preserves their multiplicities. -/
@[simp] theorem degree_relabel (t : LabeledTree n) (σ : Equiv.Perm (Fin n))
    (v : Fin n) : (t.relabel σ).degree (σ v) = t.degree v := by
  unfold degree
  symm
  apply Finset.card_bijective σ σ.bijective
  intro w
  change
    (w ∈ Finset.univ.filter (fun u : Fin n => u ≠ t.root ∧ t.parent u = v)) ↔
      (σ w ∈ Finset.univ.filter (fun u : Fin n =>
        u ≠ (t.relabel σ).root ∧ (t.relabel σ).parent u = σ v))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [relabel_root, relabel_parent]
  constructor
  · rintro ⟨hneq, hp⟩
    exact ⟨fun heq => hneq (σ.injective heq), congrArg σ hp⟩
  · rintro ⟨hneq, hp⟩
    exact ⟨fun heq => hneq (congrArg σ heq), σ.injective hp⟩

@[simp] theorem height_relabel (t : LabeledTree n) (σ : Equiv.Perm (Fin n)) :
    (t.relabel σ).height = t.height := by
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro v _
    obtain ⟨w, rfl⟩ := σ.surjective v
    rw [depth_relabel]
    exact t.depth_le_height w
  · apply Finset.sup_le
    intro v _
    rw [← t.depth_relabel σ v]
    exact (t.relabel σ).depth_le_height (σ v)

end LabeledTree
end CriticalTrees
