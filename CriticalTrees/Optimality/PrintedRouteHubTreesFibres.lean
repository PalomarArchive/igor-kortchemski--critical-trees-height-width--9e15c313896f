module

public import CriticalTrees.Optimality.PrintedRouteHubTreesGeometry
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

/-! # Counting hub-tree fibres by assignments to path positions

Position assignments identify the permutations of unary labels in a fibre.
We first bound each fibre by the number of such permutations, then use the
already proved total count to obtain equality for every composition.
-/

@[expose] public section

open scoped BigOperators

namespace CriticalTrees.Optimality

/-- Hub excluded even when its degree is one. -/
abbrev HubUnary {n : ℕ} (d : Fin n → ℕ) (h : Fin n) :=
  {v : Fin n // v ≠ h ∧ d v = 1}

theorem IsHubDegreeVector.card_unary {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) : Fintype.card (HubUnary d h) = n - Δ - 1 := by
  classical
  have hf : (Finset.univ.filter (fun v : Fin n => v ≠ h ∧ d v = 1)) =
      (Finset.univ.erase h).filter (fun v => d v = 1) := by ext v; simp
  simpa only [HubUnary, Fintype.card_subtype, hf] using hd.2.2.1

/-- Leaf paths do not meet strictly below the hub. -/
theorem hub_leaf_chains_disjoint {n : ℕ} (T : LabeledTree n) (h : Fin n)
    (hdeg : ∀ v, v ≠ h → T.degree v ≤ 1) (a b : Fin n)
    (ha : T.degree a = 0) (hb : T.degree b = 0) (i j : ℕ)
    (hi : i < T.depth a - T.depth h) (hj : j < T.depth b - T.depth h)
    (he : T.parent^[i] a = T.parent^[j] b) : a = b := by
  classical
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa using he
    | succ j =>
      have hp : T.parent (T.parent^[j] b) = a := by
        simpa only [Function.iterate_zero_apply, Function.iterate_succ_apply'] using he.symm
      have hr : T.parent^[j] b ≠ T.root := (T.depth_pos_iff _).mp (by
        rw [T.depth_iterate_parent]; omega)
      have hz : 0 < T.degree a :=
        Finset.card_pos.mpr ⟨T.parent^[j] b, by simp [hr, hp]⟩
      omega
  | succ i ih =>
    cases j with
    | zero =>
      have hp : T.parent (T.parent^[i] a) = b := by
        simpa only [Function.iterate_zero_apply, Function.iterate_succ_apply'] using he
      have hr : T.parent^[i] a ≠ T.root := (T.depth_pos_iff _).mp (by
        rw [T.depth_iterate_parent]; omega)
      have hz : 0 < T.degree b :=
        Finset.card_pos.mpr ⟨T.parent^[i] a, by simp [hr, hp]⟩
      omega
    | succ j =>
      have hp : T.parent (T.parent^[i] a) = T.parent (T.parent^[j] b) := by
        simpa only [Function.iterate_succ_apply'] using he
      have hh : T.parent (T.parent^[i] a) ≠ h := by
        intro hh
        have hd := congrArg T.depth hh
        rw [T.depth_parent, T.depth_iterate_parent] at hd
        omega
      have hia : T.parent^[i] a ≠ T.root := (T.depth_pos_iff _).mp (by
        rw [T.depth_iterate_parent]; omega)
      have hjb : T.parent^[j] b ≠ T.root := (T.depth_pos_iff _).mp (by
        rw [T.depth_iterate_parent]; omega)
      exact ih j (by omega) (by omega)
        (hub_children_unique T (hdeg _ hh) hia hjb rfl hp.symm)

abbrev HubTreeFiber {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (k : WeakComposition (Δ + 1) (n - Δ - 1)) :=
  {T : LabeledTree n // T ∈ Law.degreeFinset d ∧ pathSizes hd T = k.val}

noncomputable instance {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (k : WeakComposition (Δ + 1) (n - Δ - 1)) :
    Fintype (HubTreeFiber hd k) := Fintype.ofFinite _

/-- Positions on the root path include the hub, and positions on each leaf
path include the leaf but exclude the hub. Indices run toward the root. -/
abbrev HubSlot {Δ m : ℕ} (k : WeakComposition (Δ + 1) m) :=
  Fin (k.val 0 + 1) ⊕ (Σ j : Fin Δ, Fin (k.val j.succ + 1))

abbrev HubUnarySlot {Δ m : ℕ} (k : WeakComposition (Δ + 1) m) :=
  Fin (k.val 0) ⊕ (Σ j : Fin Δ, Fin (k.val j.succ))

theorem card_hubUnarySlot {Δ m : ℕ} (k : WeakComposition (Δ + 1) m) :
    Fintype.card (HubUnarySlot k) = m := by
  simpa only [HubUnarySlot, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    Fin.sum_univ_succ] using k.property

noncomputable def hubSlotVertex {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (k : WeakComposition (Δ + 1) (n - Δ - 1))
    (T : LabeledTree n) : HubSlot k → Fin n
  | .inl r => T.parent^[r.val] h
  | .inr ⟨j, r⟩ => T.parent^[r.val] (hubLeafEquiv hd j).val

section Positions

variable {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (hΔ : 1 ≤ Δ)
    (k : WeakComposition (Δ + 1) (n - Δ - 1))

theorem hubFiber_depth_hub (T : HubTreeFiber hd k) : T.val.depth h = k.val 0 := by
  simpa only [pathSizes_zero] using congrFun T.property.2 0

include hΔ

theorem hubFiber_depth_leaf (T : HubTreeFiber hd k) (j : Fin Δ) :
    T.val.depth (hubLeafEquiv hd j).val = k.val 0 + k.val j.succ + 1 := by
  have hdegree : T.val.degree = d := by simpa [Law.degreeFinset] using T.property.1
  have hdeg : ∀ v, v ≠ h → T.val.degree v ≤ 1 := by simpa [hdegree] using hd.2.1
  have hpos : 1 ≤ T.val.degree h := by rw [hdegree, hd.1]; exact hΔ
  have hz : T.val.degree (hubLeafEquiv hd j).val = 0 :=
    (congrFun hdegree _).trans (hubLeafEquiv hd j).property.2
  have hgt := hub_leaf_depth_gt T.val h hdeg hpos _ hz
  have hk := congrFun T.property.2 j.succ
  rw [pathSizes_succ, hubFiber_depth_hub hd k T] at hk
  rw [hubFiber_depth_hub hd k T] at hgt
  omega

theorem hubSlotVertex_injective (T : HubTreeFiber hd k) :
    Function.Injective (hubSlotVertex hd k T.val) := by
  intro p q he
  have hdegree : T.val.degree = d := by simpa [Law.degreeFinset] using T.property.1
  have hdeg : ∀ v, v ≠ h → T.val.degree v ≤ 1 := by simpa [hdegree] using hd.2.1
  have hhub := hubFiber_depth_hub hd k T
  cases p with
  | inl r =>
    cases q with
    | inl s =>
      have hh := congrArg T.val.depth he
      simp only [hubSlotVertex, T.val.depth_iterate_parent, hhub] at hh
      have := r.isLt
      have := s.isLt
      exact congrArg Sum.inl (Fin.ext (by omega))
    | inr q =>
      rcases q with ⟨j, s⟩
      have hh := congrArg T.val.depth he
      simp only [hubSlotVertex, T.val.depth_iterate_parent,
        hubFiber_depth_leaf hd hΔ k T, hhub] at hh
      have := r.isLt
      have := s.isLt
      omega
  | inr p =>
    rcases p with ⟨i, r⟩
    cases q with
    | inl s =>
      have hh := congrArg T.val.depth he
      simp only [hubSlotVertex, T.val.depth_iterate_parent,
        hubFiber_depth_leaf hd hΔ k T, hhub] at hh
      have := r.isLt
      have := s.isLt
      omega
    | inr q =>
      rcases q with ⟨j, s⟩
      have hr := r.isLt
      have hs := s.isLt
      have hz (a : Fin Δ) : T.val.degree (hubLeafEquiv hd a).val = 0 :=
        (congrFun hdegree _).trans (hubLeafEquiv hd a).property.2
      have hl := hub_leaf_chains_disjoint T.val h hdeg _ _ (hz i) (hz j) r.val s.val
        (by rw [hubFiber_depth_leaf hd hΔ k T, hhub]; omega)
        (by rw [hubFiber_depth_leaf hd hΔ k T, hhub]; omega) he
      have hij : i = j := (hubLeafEquiv hd).injective (Subtype.ext hl)
      subst j
      have hh := congrArg T.val.depth he
      simp only [hubSlotVertex, T.val.depth_iterate_parent,
        hubFiber_depth_leaf hd hΔ k T] at hh
      have hrs : r = s := Fin.ext (by omega)
      subst s
      rfl

omit hΔ in
include hd in
theorem card_hubSlot : Fintype.card (HubSlot k) = n := by
  have hs := k.property
  rw [Fin.sum_univ_succ] at hs
  have hn := hd.delta_lt
  simp only [HubSlot, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  omega

theorem hubSlotVertex_surjective (T : HubTreeFiber hd k) :
    Function.Surjective (hubSlotVertex hd k T.val) := by
  let e : HubSlot k ≃ Fin n := Fintype.equivOfCardEq (by
    rw [card_hubSlot hd k, Fintype.card_fin])
  exact (Finite.injective_iff_surjective_of_equiv e).mp
    (hubSlotVertex_injective hd hΔ k T)

/-- Parent on abstract path positions, independent of the tree's labels. -/
def hubSlotParent : HubSlot k → HubSlot k
  | .inl r => if hr : r.val + 1 < k.val 0 + 1 then .inl ⟨r.val + 1, hr⟩ else .inl r
  | .inr ⟨j, r⟩ => if hr : r.val + 1 < k.val j.succ + 1 then
      .inr ⟨j, ⟨r.val + 1, hr⟩⟩ else .inl 0

omit hΔ in
theorem hubSlotVertex_root (T : HubTreeFiber hd k) :
    hubSlotVertex hd k T.val (.inl (Fin.last (k.val 0))) = T.val.root := by
  change T.val.parent^[k.val 0] h = T.val.root
  rw [← hubFiber_depth_hub hd k T]
  exact T.val.iterate_depth h

theorem hubSlotVertex_parent (T : HubTreeFiber hd k) (p : HubSlot k) :
    T.val.parent (hubSlotVertex hd k T.val p) =
      hubSlotVertex hd k T.val (hubSlotParent k p) := by
  have hdegree : T.val.degree = d := by simpa [Law.degreeFinset] using T.property.1
  have hdeg : ∀ v, v ≠ h → T.val.degree v ≤ 1 := by simpa [hdegree] using hd.2.1
  cases p with
  | inl r =>
    by_cases hr : r.val + 1 < k.val 0 + 1
    · simp only [hubSlotParent, hr, ↓reduceDIte, hubSlotVertex]
      exact (Function.iterate_succ_apply' T.val.parent r.val h).symm
    · have he : r = Fin.last (k.val 0) := Fin.ext (by have := r.isLt; simp; omega)
      simp only [hubSlotParent, hr, ↓reduceDIte]
      rw [he, hubSlotVertex_root hd k T, T.val.parent_root]
  | inr p =>
    rcases p with ⟨j, r⟩
    by_cases hr : r.val + 1 < k.val j.succ + 1
    · simp only [hubSlotParent, hr, ↓reduceDIte, hubSlotVertex]
      exact (Function.iterate_succ_apply' T.val.parent r.val _).symm
    · have he : r.val = k.val j.succ := by have := r.isLt; omega
      simp only [hubSlotParent, hr, ↓reduceDIte, hubSlotVertex, Fin.val_zero,
        Function.iterate_zero_apply]
      rw [← Function.iterate_succ_apply' T.val.parent]
      have hp := hub_parent_iterate_eq T.val h hdeg (hubLeafEquiv hd j).val
        (by rw [hubFiber_depth_hub hd k T, hubFiber_depth_leaf hd hΔ k T]; omega)
      rw [hubFiber_depth_hub hd k T, hubFiber_depth_leaf hd hΔ k T] at hp
      convert hp using 1; congr 1; omega

/-- Equality of all position labels determines the actual rooted parent map. -/
theorem hubFiber_ext (T S : HubTreeFiber hd k)
    (he : hubSlotVertex hd k T.val = hubSlotVertex hd k S.val) : T = S := by
  apply Subtype.ext
  apply LabeledTree.ext
  · exact (hubSlotVertex_root hd k T).symm.trans
      ((congrFun he _).trans (hubSlotVertex_root hd k S))
  · funext v
    obtain ⟨p, rfl⟩ := hubSlotVertex_surjective hd hΔ k T v
    rw [hubSlotVertex_parent hd hΔ k T, congrFun he p,
      hubSlotVertex_parent hd hΔ k S, congrFun he]

def hubUnarySlotInclusion : HubUnarySlot k → HubSlot k
  | .inl r => .inl r.succ
  | .inr ⟨j, r⟩ => .inr ⟨j, r.succ⟩

omit hΔ in
theorem hubUnarySlotInclusion_injective : Function.Injective (hubUnarySlotInclusion k) := by
  intro p q he
  cases p with
  | inl r =>
    cases q with
    | inl s => exact congrArg Sum.inl (Fin.succ_injective _ (Sum.inl.inj he))
    | inr q => cases he
  | inr p =>
    rcases p with ⟨i, r⟩
    cases q with
    | inl s => cases he
    | inr q =>
      rcases q with ⟨j, s⟩
      have hij : i = j := congrArg Sigma.fst (Sum.inr.inj he)
      subst j
      have hrs : r.succ = s.succ := by simpa using Sum.inr.inj he
      have hrs' := Fin.succ_injective _ hrs
      subst s
      rfl

theorem hubUnarySlotVertex_mem (T : HubTreeFiber hd k) (p : HubUnarySlot k) :
    let v := hubSlotVertex hd k T.val (hubUnarySlotInclusion k p)
    v ≠ h ∧ d v = 1 := by
  classical
  have hdegree : T.val.degree = d := by simpa [Law.degreeFinset] using T.property.1
  have hhub := hubFiber_depth_hub hd k T
  suffices hh : ∃ v u : Fin n,
      hubSlotVertex hd k T.val (hubUnarySlotInclusion k p) = v ∧ v ≠ h ∧
      u ≠ T.val.root ∧ T.val.parent u = v by
    obtain ⟨v, u, he, hv, hu, hp⟩ := hh
    dsimp only
    rw [he]
    refine ⟨hv, ?_⟩
    have hpos : 0 < T.val.degree v := Finset.card_pos.mpr ⟨u, by simp [hu, hp]⟩
    have hle := hd.2.1 v hv
    rw [hdegree] at hpos
    omega
  cases p with
  | inl r =>
    refine ⟨T.val.parent^[r.val + 1] h, T.val.parent^[r.val] h, rfl, ?_, ?_, ?_⟩
    · intro he
      have hh := congrArg T.val.depth he
      rw [T.val.depth_iterate_parent, hhub] at hh
      have := r.isLt
      omega
    · apply (T.val.depth_pos_iff _).mp
      rw [T.val.depth_iterate_parent, hhub]
      exact Nat.sub_pos_of_lt r.isLt
    · exact (Function.iterate_succ_apply' T.val.parent r.val h).symm
  | inr p =>
    rcases p with ⟨j, r⟩
    let l := (hubLeafEquiv hd j).val
    refine ⟨T.val.parent^[r.val + 1] l, T.val.parent^[r.val] l, rfl, ?_, ?_, ?_⟩
    · intro he
      have hh := congrArg T.val.depth he
      rw [T.val.depth_iterate_parent, hhub] at hh
      have hl := hubFiber_depth_leaf hd hΔ k T j
      change T.val.depth l = _ at hl
      have := r.isLt
      omega
    · apply (T.val.depth_pos_iff _).mp
      rw [T.val.depth_iterate_parent]
      have hl := hubFiber_depth_leaf hd hΔ k T j
      change T.val.depth l = _ at hl
      have := r.isLt
      omega
    · exact (Function.iterate_succ_apply' T.val.parent r.val l).symm

/-- The unary-position assignment is a bijection to the unary labels. -/
noncomputable def hubUnaryEquiv (T : HubTreeFiber hd k) : HubUnarySlot k ≃ HubUnary d h :=
  Equiv.ofBijective
    (fun p => ⟨hubSlotVertex hd k T.val (hubUnarySlotInclusion k p),
      hubUnarySlotVertex_mem hd hΔ k T p⟩)
    (by
      have hinj : Function.Injective (fun p =>
          (⟨hubSlotVertex hd k T.val (hubUnarySlotInclusion k p),
            hubUnarySlotVertex_mem hd hΔ k T p⟩ : HubUnary d h)) := by
        intro p q he
        exact hubUnarySlotInclusion_injective k
          (hubSlotVertex_injective hd hΔ k T (congrArg Subtype.val he))
      refine ⟨hinj, ?_⟩
      let e : HubUnarySlot k ≃ HubUnary d h := Fintype.equivOfCardEq (by
        rw [card_hubUnarySlot, hd.card_unary])
      exact (Finite.injective_iff_surjective_of_equiv e).mp hinj)

theorem hubUnaryEquiv_injective : Function.Injective (hubUnaryEquiv hd hΔ k) := by
  intro T S he
  apply hubFiber_ext hd hΔ k T S
  funext p
  cases p with
  | inl r =>
    refine Fin.cases ?_ (fun r => ?_) r
    · rfl
    · exact congrArg Subtype.val (congrArg (fun e => e (.inl r)) he)
  | inr p =>
    rcases p with ⟨j, r⟩
    refine Fin.cases ?_ (fun r => ?_) r
    · rfl
    · exact congrArg Subtype.val (congrArg (fun e => e (.inr ⟨j, r⟩)) he)

theorem card_hubTreeFiber_le : Fintype.card (HubTreeFiber hd k) ≤ (n - Δ - 1).factorial := by
  classical
  have hi := Fintype.card_le_of_injective (hubUnaryEquiv hd hΔ k)
    (hubUnaryEquiv_injective hd hΔ k)
  let e : HubUnarySlot k ≃ HubUnary d h := Fintype.equivOfCardEq (by
    rw [card_hubUnarySlot, hd.card_unary])
  rwa [Fintype.card_equiv e, card_hubUnarySlot] at hi

end Positions

theorem card_hubTreeFiber_eq_filter {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (k : WeakComposition (Δ + 1) (n - Δ - 1)) :
    Fintype.card (HubTreeFiber hd k) =
      ((Law.degreeFinset d).filter fun T => pathSizes hd T = k.val).card := by
  classical
  let : Fintype (LabeledTree n) := Fintype.ofFinite _
  rw [Fintype.card_subtype]
  congr 1
  ext T
  simp [Law.degreeFinset]

/-- Partition any subset of the degree fibre by its actual size vectors. -/
theorem card_hub_subset_eq_sum_fibres {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (hΔ : 1 ≤ Δ)
    (s : Finset (LabeledTree n)) (hs : s ⊆ Law.degreeFinset d) :
    s.card = ∑ k : WeakComposition (Δ + 1) (n - Δ - 1),
      (s.filter fun T => pathSizes hd T = k.val).card := by
  classical
  have hp := Finset.card_eq_sum_card_fiberwise
    (s := s)
    (t := (Finset.univ : Finset (WeakComposition (Δ + 1) (n - Δ - 1))).image Subtype.val)
    (f := pathSizes hd) (by
      intro T hT
      exact Finset.mem_image.mpr
        ⟨⟨pathSizes hd T, sum_pathSizes hd hΔ T (hs hT)⟩, Finset.mem_univ _, rfl⟩)
  rw [Finset.sum_image (by
    intro a _ b _ he
    exact Subtype.ext he)] at hp
  exact hp

/-- Every weak composition has exactly `m!` trees. Unary-position assignments
give the upper bound; the exact total count forces equality in every fibre. -/
theorem card_pathSizes_fiber {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (hΔ : 1 ≤ Δ)
    (k : WeakComposition (Δ + 1) (n - Δ - 1)) :
    ((Law.degreeFinset d).filter fun T => pathSizes hd T = k.val).card =
      (n - Δ - 1).factorial := by
  classical
  have hle (l : WeakComposition (Δ + 1) (n - Δ - 1))
      (_hl : l ∈ (Finset.univ : Finset (WeakComposition (Δ + 1) (n - Δ - 1)))) :
      ((Law.degreeFinset d).filter fun T => pathSizes hd T = l.val).card ≤
        (n - Δ - 1).factorial := by
    rw [← card_hubTreeFiber_eq_filter]
    exact card_hubTreeFiber_le hd hΔ l
  have hsum := card_hub_subset_eq_sum_fibres hd hΔ (Law.degreeFinset d) (fun _ he => he)
  have heq : (∑ l : WeakComposition (Δ + 1) (n - Δ - 1),
      ((Law.degreeFinset d).filter fun T => pathSizes hd T = l.val).card) =
      ∑ _l : WeakComposition (Δ + 1) (n - Δ - 1), (n - Δ - 1).factorial := by
    rw [← hsum, card_hub_degreeFinset hd]
    simp [Nat.mul_comm]
  exact (Finset.sum_eq_sum_iff_of_le hle).mp heq k (Finset.mem_univ _)

/-- Fixed reference assignment of unary labels to unary positions. -/
noncomputable def hubUnaryPositionEquiv {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (k : WeakComposition (Δ + 1) (n - Δ - 1)) :
    HubUnarySlot k ≃ HubUnary d h :=
  Fintype.equivOfCardEq (by rw [card_hubUnarySlot, hd.card_unary])

/-- The permutation recording a tree's unary-position assignment relative
to the fixed reference assignment. -/
noncomputable def hubTreeFiberPermutation {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (hΔ : 1 ≤ Δ)
    (k : WeakComposition (Δ + 1) (n - Δ - 1)) (T : HubTreeFiber hd k) :
    Equiv.Perm (HubUnary d h) :=
  (hubUnaryPositionEquiv hd k).symm.trans (hubUnaryEquiv hd hΔ k T)

theorem hubTreeFiberPermutation_injective {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (hΔ : 1 ≤ Δ)
    (k : WeakComposition (Δ + 1) (n - Δ - 1)) :
    Function.Injective (hubTreeFiberPermutation hd hΔ k) := by
  intro T S he
  apply hubUnaryEquiv_injective hd hΔ k
  apply Equiv.ext
  intro p
  have hh := congrArg (fun σ : Equiv.Perm (HubUnary d h) =>
    σ (hubUnaryPositionEquiv hd k p)) he
  simpa only [hubTreeFiberPermutation, Equiv.trans_apply, Equiv.symm_apply_apply] using hh

/-- The concrete assignment map gives a permutation parametrization of every
size fibre. Finite cardinality supplies its inverse without dependent casts. -/
noncomputable def hubTreeFiberPermEquiv {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (hΔ : 1 ≤ Δ)
    (k : WeakComposition (Δ + 1) (n - Δ - 1)) :
    Equiv.Perm (HubUnary d h) ≃ HubTreeFiber hd k :=
  (Equiv.ofBijective (hubTreeFiberPermutation hd hΔ k) (by
    have hi := hubTreeFiberPermutation_injective hd hΔ k
    refine ⟨hi, ?_⟩
    let e : HubTreeFiber hd k ≃ Equiv.Perm (HubUnary d h) := Fintype.equivOfCardEq (by
      rw [card_hubTreeFiber_eq_filter, card_pathSizes_fiber hd hΔ,
        Fintype.card_perm, hd.card_unary])
    exact (Finite.injective_iff_surjective_of_equiv e).mp hi)).symm

end CriticalTrees.Optimality
