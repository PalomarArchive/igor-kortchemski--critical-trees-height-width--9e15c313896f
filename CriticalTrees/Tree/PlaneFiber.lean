module

public import CriticalTrees.Tree.PlaneRealization

/-! # Recovering the actual sibling orders of a labelled plane tree -/

@[expose] public section

open scoped BigOperators

namespace CriticalTrees.LabeledPlaneTree

variable {n : ℕ}

/-- The actual child indices at a labelled vertex, transported through its label. -/
noncomputable def childOrderAt (p : LabeledPlaneTree n) (u : p.tree.Vertex) :
    p.forget.ChildOrder (p.label u) :=
  ((finCongr (p.forget_degree u)).trans (p.tree.childAddressEquiv u)).trans
    (p.forgetChildEquiv u)

/-- The orders recovered from the actual labelled child occurrences. -/
noncomputable def childOrders (p : LabeledPlaneTree n) (v : Fin n) :
    p.forget.ChildOrder v :=
  Equiv.piCongrLeft (fun v => p.forget.ChildOrder v) p.label p.childOrderAt v

theorem childOrders_label (p : LabeledPlaneTree n) (u : p.tree.Vertex) :
    p.childOrders (p.label u) = p.childOrderAt u := by
  exact Equiv.piCongrLeft_apply_apply _ _ _ _

theorem childOrders_child (p : LabeledPlaneTree n) (u : p.tree.Vertex)
    (i : Fin (p.tree.vertexDegree u)) :
    (p.childOrders (p.label u) ((finCongr (p.forget_degree u)).symm i)).val =
      p.label (p.tree.childVertex u i) := by
  rw [childOrders_label]
  change p.label (p.tree.childVertex u
    ((finCongr (p.forget_degree u)) ((finCongr (p.forget_degree u)).symm i))) = _
  rw [Equiv.apply_symm_apply]

/-- Recovered orders reconstruct the original address of every labelled occurrence. -/
theorem addressOf_childOrders (p : LabeledPlaneTree n) (u : p.tree.Vertex) :
    p.forget.addressOf p.childOrders (p.label u) = u.val := by
  induction u using (measure (fun u : p.tree.Vertex => u.val.length)).wf.induction with
  | h u ih =>
    by_cases hu : u = p.tree.rootVertex
    · subst u
      exact p.forget.addressOf_root p.childOrders
    · obtain ⟨i, hi⟩ := p.tree.exists_childVertex (p.tree.vertexParent u) u hu rfl
      have hlt : (p.tree.vertexParent u).val.length < u.val.length := by
        have hne : u.val ≠ [] := fun h => hu (Subtype.ext h)
        have hpos := List.length_pos_iff.mpr hne
        simp only [PlaneTree.vertexParent_length]
        omega
      have hchild := p.forget.addressOf_child p.childOrders
        (p.label (p.tree.vertexParent u))
        ((finCongr (p.forget_degree (p.tree.vertexParent u))).symm i)
      rw [p.childOrders_child, hi, ih _ hlt] at hchild
      simpa only [finCongr_symm_apply_coe] using hchild.trans
        (congrArg Subtype.val hi)

theorem addressOf_childOrders_symm (p : LabeledPlaneTree n) (w : Fin n) :
    p.forget.addressOf p.childOrders w = (p.label.symm w).val := by
  simpa only [Equiv.apply_symm_apply] using p.addressOf_childOrders (p.label.symm w)

/-- Inverse-label address coordinates determine both the ordered shape and its labels. -/
theorem ext_of_label_symm_val (p q : LabeledPlaneTree n)
    (h : ∀ w : Fin n, (p.label.symm w).val = (q.label.symm w).val) : p = q := by
  have ht : p.tree = q.tree := by
    apply PlaneTree.eq_of_mem_vertices_iff
    intro u
    constructor
    · intro hu
      let v : p.tree.Vertex := ⟨u, hu⟩
      have hv := h (p.label v)
      simp only [Equiv.symm_apply_apply] at hv
      change u = (q.label.symm (p.label v)).val at hv
      rw [hv]
      exact (q.label.symm (p.label v)).property
    · intro hu
      let v : q.tree.Vertex := ⟨u, hu⟩
      have hv := h (q.label v)
      simp only [Equiv.symm_apply_apply] at hv
      change (p.label.symm (q.label v)).val = u at hv
      rw [← hv]
      exact (p.label.symm (q.label v)).property
  cases p with
  | mk t htSize e =>
    cases q with
    | mk s hsSize f =>
      dsimp only at ht h
      subst s
      have hef : e = f := by
        apply Equiv.symm_bijective.injective
        apply Equiv.ext
        intro w
        exact Subtype.ext (h w)
      subst f
      rfl

end CriticalTrees.LabeledPlaneTree

namespace CriticalTrees.LabeledTree

variable {n : ℕ}

/-- Child orders are determined by their addresses of the distinct labels. -/
theorem childOrders_eq_of_addressOf (T : LabeledTree n)
    (O P : ∀ v, T.ChildOrder v)
    (h : ∀ w, T.addressOf O w = T.addressOf P w) : O = P := by
  funext v
  apply Equiv.ext
  intro i
  apply Subtype.ext
  have hw := T.followOrders_addressOf P (O v i).val
  rw [← h (O v i).val, T.addressOf_child O v i, h v,
    T.followOrders_append, T.followOrders_addressOf P v, Option.bind_some,
    T.followOrders_singleton P v i] at hw
  exact (Option.some.inj hw).symm

/-- Recover actual child orders from a member of the exact forget-order fibre. -/
noncomputable def fiberChildOrders (T : LabeledTree n)
    (p : {p : LabeledPlaneTree n // p.forget = T}) : ∀ v, T.ChildOrder v :=
  p.property ▸ p.val.childOrders

theorem addressOf_fiberChildOrders (T : LabeledTree n)
    (p : {p : LabeledPlaneTree n // p.forget = T}) (w : Fin n) :
    T.addressOf (T.fiberChildOrders p) w = (p.val.label.symm w).val := by
  rcases p with ⟨p, hp⟩
  subst T
  exact p.addressOf_childOrders_symm w

/-- The actual labelled plane realization lies in the exact forget-order fibre. -/
noncomputable def realizeFiber (T : LabeledTree n) (O : ∀ v, T.ChildOrder v) :
    {p : LabeledPlaneTree n // p.forget = T} :=
  ⟨T.realize O, T.forget_realize O⟩

theorem realizeFiber_childOrders (T : LabeledTree n)
    (p : {p : LabeledPlaneTree n // p.forget = T}) :
    T.realizeFiber (T.fiberChildOrders p) = p := by
  apply Subtype.ext
  apply LabeledPlaneTree.ext_of_label_symm_val
  intro w
  change T.addressOf (T.fiberChildOrders p) w = (p.val.label.symm w).val
  exact T.addressOf_fiberChildOrders p w

theorem fiberChildOrders_realize (T : LabeledTree n) (O : ∀ v, T.ChildOrder v) :
    T.fiberChildOrders (T.realizeFiber O) = O := by
  apply T.childOrders_eq_of_addressOf
  intro w
  exact T.addressOf_fiberChildOrders (T.realizeFiber O) w

/-- Forgetting plane order has exactly the independent actual child-order choices as fibre. -/
noncomputable def planeFiberEquiv (T : LabeledTree n) :
    {p : LabeledPlaneTree n // p.forget = T} ≃ (∀ v, T.ChildOrder v) where
  toFun := T.fiberChildOrders
  invFun := T.realizeFiber
  left_inv := T.realizeFiber_childOrders
  right_inv := T.fiberChildOrders_realize

/-- Exact fixed-labelled-tree plane fibre cardinality, including equal-shaped siblings. -/
theorem card_planeFiber (T : LabeledTree n) :
    Nat.card {p : LabeledPlaneTree n // p.forget = T} =
      ∏ v : Fin n, (T.degree v).factorial := by
  rw [Nat.card_congr T.planeFiberEquiv, Nat.card_eq_fintype_card]
  exact T.card_childOrders

end CriticalTrees.LabeledTree
