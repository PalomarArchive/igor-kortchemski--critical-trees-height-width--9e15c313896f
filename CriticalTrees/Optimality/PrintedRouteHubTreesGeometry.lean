module

public import CriticalTrees.Optimality.PrintedRoute
public import CriticalTrees.Optimality.PrintedRouteStarsBars
public import CriticalTrees.Tree.FoataFuchs.WordCount

/-! # Geometry of trees with one hub

The leaf enumeration is fixed by the degree vector, independently of the tree.
The size-fibre count is supplied by `PrintedRouteHubTreesFibres`.
-/

@[expose] public section

open scoped BigOperators

namespace CriticalTrees.Optimality

theorem IsHubDegreeVector.delta_lt {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) : Δ < n := by
  have hc := Finset.card_filter_le (s := Finset.univ.erase h) (fun i => d i = 0)
  rw [hd.2.2.2] at hc
  simp only [Finset.card_erase_of_mem (Finset.mem_univ h), Finset.card_univ,
    Fintype.card_fin] at hc
  have := h.isLt
  omega

/-- The leaf carrier excludes the hub, including when the degree vector is
being used outside its positive-hub domain. -/
abbrev HubLeaf {n : ℕ} (d : Fin n → ℕ) (h : Fin n) :=
  {v : Fin n // v ≠ h ∧ d v = 0}

theorem IsHubDegreeVector.card_leaf {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) : Fintype.card (HubLeaf d h) = Δ := by
  classical
  have hf : (Finset.univ.filter (fun v : Fin n => v ≠ h ∧ d v = 0)) =
      (Finset.univ.erase h).filter (fun v => d v = 0) := by
    ext v
    simp
  simpa only [HubLeaf, Fintype.card_subtype, hf] using hd.2.2.2

/-- A fixed enumeration of the leaves; no tree or child ordering is involved. -/
noncomputable def hubLeafEquiv {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) : Fin Δ ≃ HubLeaf d h :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, hd.card_leaf])

/-- Part zero is the root-to-hub depth. Part `j+1` counts internal vertices
between the hub and the `j`-th leaf. -/
noncomputable def pathSizes {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (T : LabeledTree n) : Fin (Δ + 1) → ℕ :=
  Fin.cases (T.depth h)
    (fun j => T.depth (hubLeafEquiv hd j).val - T.depth h - 1)

@[simp] theorem pathSizes_zero {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (T : LabeledTree n) :
    pathSizes hd T 0 = T.depth h := rfl

@[simp] theorem pathSizes_succ {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (T : LabeledTree n) (j : Fin Δ) :
    pathSizes hd T j.succ = T.depth (hubLeafEquiv hd j).val - T.depth h - 1 := rfl

/-- Two children of a vertex of degree at most one coincide. -/
theorem hub_children_unique {n : ℕ} (T : LabeledTree n) {a u v : Fin n}
    (ha : T.degree a ≤ 1) (hu : u ≠ T.root) (hv : v ≠ T.root)
    (hpu : T.parent u = a) (hpv : T.parent v = a) : u = v := by
  classical
  have hcard : (Finset.univ.filter (fun w => w ≠ T.root ∧ T.parent w = a)).card ≤ 1 := ha
  exact (Finset.card_le_one.mp hcard) u (by simp [hu, hpu]) v (by simp [hv, hpv])

/-- Up to the hub's depth there is only one vertex at each depth. -/
theorem hub_depth_level_unique {n : ℕ} (T : LabeledTree n) (h : Fin n)
    (hdeg : ∀ v, v ≠ h → T.degree v ≤ 1) (r : ℕ)
    (hr : r ≤ T.depth h) (u v : Fin n) (hu : T.depth u = r) (hv : T.depth v = r) :
    u = v := by
  induction r generalizing u v with
  | zero =>
    exact ((T.depth_eq_zero_iff u).mp hu).trans ((T.depth_eq_zero_iff v).mp hv).symm
  | succ r ih =>
    have hur : u ≠ T.root := (T.depth_pos_iff u).mp (by omega)
    have hvr : v ≠ T.root := (T.depth_pos_iff v).mp (by omega)
    have hdu : T.depth (T.parent u) = r := by rw [T.depth_parent, hu]; omega
    have hdv : T.depth (T.parent v) = r := by rw [T.depth_parent, hv]; omega
    have hp := ih (by omega) (T.parent u) (T.parent v) hdu hdv
    have hph : T.parent u ≠ h := by intro he; rw [he] at hdu; omega
    exact hub_children_unique T (hdeg _ hph) hur hvr rfl hp.symm

/-- Every leaf is strictly below the hub in depth. -/
theorem hub_leaf_depth_gt {n : ℕ} (T : LabeledTree n) (h : Fin n)
    (hdeg : ∀ v, v ≠ h → T.degree v ≤ 1) (hpos : 1 ≤ T.degree h)
    (v : Fin n) (hv : T.degree v = 0) : T.depth h < T.depth v := by
  classical
  by_contra hlt
  have hle : T.depth v ≤ T.depth h := by omega
  let k := T.depth h - T.depth v
  have heq : v = T.parent^[k] h := by
    apply hub_depth_level_unique T h hdeg (T.depth v) hle v _ rfl
    rw [T.depth_iterate_parent]
    dsimp [k]
    omega
  by_cases hk : k = 0
  · have hvh : v = h := by simpa [hk] using heq
    rw [hvh] at hv
    omega
  · let u := T.parent^[k - 1] h
    have hparent : T.parent u = v := by
      rw [heq]
      dsimp [u]
      rw [← Function.iterate_succ_apply' T.parent]
      congr 1
      omega
    have hdu : T.depth u = T.depth v + 1 := by
      dsimp [u, k]
      rw [T.depth_iterate_parent]
      dsimp [k] at hk
      omega
    have hur : u ≠ T.root := (T.depth_pos_iff u).mp (by omega)
    have hp : 0 < T.degree v :=
      Finset.card_pos.mpr ⟨u, by simp [hur, hparent]⟩
    omega

/-- Every vertex at or below the hub's depth has the hub on its parent path. -/
theorem hub_parent_iterate_eq {n : ℕ} (T : LabeledTree n) (h : Fin n)
    (hdeg : ∀ v, v ≠ h → T.degree v ≤ 1) (v : Fin n)
    (hv : T.depth h ≤ T.depth v) :
    T.parent^[T.depth v - T.depth h] v = h := by
  apply hub_depth_level_unique T h hdeg (T.depth h) le_rfl
  · rw [T.depth_iterate_parent]
    omega
  · rfl

/-- Internal vertices of the parent segment from a leaf to the hub. The
endpoints are excluded. -/
noncomputable def strictHubLeafPath {n : ℕ} (T : LabeledTree n) (h v : Fin n) :
    Finset (Fin n) :=
  ((Finset.range (T.depth v - T.depth h)).erase 0).image (fun r => T.parent^[r] v)

theorem card_strictHubLeafPath {n : ℕ} (T : LabeledTree n) (h v : Fin n) :
    (strictHubLeafPath T h v).card = T.depth v - T.depth h - 1 := by
  classical
  unfold strictHubLeafPath
  rw [Finset.card_image_of_injOn]
  · by_cases hp : 0 < T.depth v - T.depth h
    · rw [Finset.card_erase_of_mem (by simpa using hp), Finset.card_range]
    · have hz : T.depth v - T.depth h = 0 := by omega
      simp [hz]
  · intro i hi j hj he
    have hi' := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
    have hj' := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
    have he' := congrArg T.depth he
    simp only [T.depth_iterate_parent] at he'
    omega

theorem pathSizes_succ_eq_card {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (T : LabeledTree n) (j : Fin Δ) :
    pathSizes hd T j.succ = (strictHubLeafPath T h (hubLeafEquiv hd j).val).card := by
  rw [pathSizes_succ, card_strictHubLeafPath]

/-- A deepest vertex is a leaf, since any child would have greater depth. -/
theorem hub_exists_deepest_leaf {n : ℕ} (T : LabeledTree n) :
    ∃ v : Fin n, T.degree v = 0 ∧ T.depth v = T.height := by
  classical
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup (s := Finset.univ)
    (f := T.depth) ⟨T.root, Finset.mem_univ _⟩
  refine ⟨v, ?_, hv.symm⟩
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨hwr, hp⟩ := (Finset.mem_filter.mp hw).2
  have hd := T.depth_eq_parent_add_one w hwr
  rw [hp] at hd
  have := T.depth_le_height w
  change T.height = T.depth v at hv
  omega

/-- Exact height in the path coordinates on the actual degree fibre. -/
theorem height_eq_pathSizes {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (hΔ : 1 ≤ Δ)
    (T : LabeledTree n) (hT : T ∈ Law.degreeFinset d) :
    T.height = pathSizes hd T 0 + 1 +
      (Finset.univ.erase (0 : Fin (Δ + 1))).sup (pathSizes hd T) := by
  classical
  have hdegree : T.degree = d := by simpa [Law.degreeFinset] using hT
  have hdeg : ∀ v, v ≠ h → T.degree v ≤ 1 := by simpa [hdegree] using hd.2.1
  have hpos : 1 ≤ T.degree h := by rw [hdegree, hd.1]; exact hΔ
  obtain ⟨v, hv, hvheight⟩ := hub_exists_deepest_leaf T
  have hvh : v ≠ h := by intro he; subst v; omega
  let l : HubLeaf d h := ⟨v, hvh, by rw [← hdegree]; exact hv⟩
  let j := (hubLeafEquiv hd).symm l
  have hj : (hubLeafEquiv hd j).val = v := by simp [j, l]
  have hgt := hub_leaf_depth_gt T h hdeg hpos v hv
  have hsup : (Finset.univ.erase (0 : Fin (Δ + 1))).sup (pathSizes hd T) =
      T.height - T.depth h - 1 := by
    apply Nat.le_antisymm
    · apply Finset.sup_le
      intro i hi
      revert hi
      refine Fin.cases ?_ (fun a => ?_) i
      · intro hi
        exact False.elim ((Finset.ne_of_mem_erase hi) rfl)
      · intro _
        rw [pathSizes_succ]
        have := T.depth_le_height (hubLeafEquiv hd a).val
        omega
    · have hmem : j.succ ∈ Finset.univ.erase (0 : Fin (Δ + 1)) := by simp
      have hh := Finset.le_sup (f := pathSizes hd T) hmem
      simpa only [pathSizes_succ, hj, hvheight] using hh
  rw [pathSizes_zero, hsup]
  omega

/-- Summing the depth change along all edges, grouped by their parent. -/
theorem hub_sum_degree_depth {n : ℕ} (T : LabeledTree n) :
    (∑ v, T.degree v * (T.depth v + 1)) = ∑ v, T.depth v := by
  classical
  have hsplit := Finset.sum_fiberwise' (Finset.univ.erase T.root) T.parent
    (fun v => T.depth v + 1)
  have hf (v : Fin n) :
      ((Finset.univ.erase T.root).filter (fun w => T.parent w = v)).card = T.degree v := by
    congr 1
    ext w
    simp
  simp only [Finset.sum_const, smul_eq_mul, hf] at hsplit
  rw [hsplit]
  calc
    (∑ v ∈ Finset.univ.erase T.root, (T.depth (T.parent v) + 1)) =
        ∑ v ∈ Finset.univ.erase T.root, T.depth v := by
      apply Finset.sum_congr rfl
      intro v hv
      exact (T.depth_eq_parent_add_one v (Finset.ne_of_mem_erase hv)).symm
    _ = ∑ v, T.depth v := by
      simpa using Finset.sum_erase_add (Finset.univ : Finset (Fin n)) T.depth
        (Finset.mem_univ T.root)

/-- Total leaf depth follows by summing the degree-weighted edge identity.
This avoids constructing or comparing lists of unary vertices. -/
theorem hub_sum_leaf_depth {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (hΔ : 1 ≤ Δ)
    (T : LabeledTree n) (hT : T ∈ Law.degreeFinset d) :
    (∑ l : HubLeaf d h, T.depth l.val) = n - 1 + (Δ - 1) * T.depth h := by
  classical
  have hdegree : T.degree = d := by simpa [Law.degreeFinset] using hT
  have hpoint (v : Fin n) :
      T.degree v * (T.depth v + 1) + (if v ≠ h ∧ d v = 0 then T.depth v else 0) =
      T.depth v + T.degree v + (if v = h then (Δ - 1) * T.depth h else 0) := by
    rw [hdegree]
    by_cases hv : v = h
    · subst v
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, hd.1,
        Nat.add_zero]
      have hsub : Δ - 1 + 1 = Δ := Nat.sub_add_cancel hΔ
      nlinarith
    · have hle := hd.2.1 v hv
      interval_cases d v <;> simp [hv]
  have hsum := congrArg (fun f : Fin n → ℕ => ∑ v, f v) (funext hpoint)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hsum
  rw [hub_sum_degree_depth] at hsum
  have hdeg : (∑ v, T.degree v) = n - 1 := by
    have := T.sum_degree_add_one
    omega
  rw [hdeg] at hsum
  have hleaf : (∑ v : Fin n, if v ≠ h ∧ d v = 0 then T.depth v else 0) =
      ∑ l : HubLeaf d h, T.depth l.val := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  rw [hleaf] at hsum
  omega

/-- The actual path sizes form a weak composition of the unary-label count. -/
theorem sum_pathSizes {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (hΔ : 1 ≤ Δ)
    (T : LabeledTree n) (hT : T ∈ Law.degreeFinset d) :
    (∑ i, pathSizes hd T i) = n - Δ - 1 := by
  classical
  have hdegree : T.degree = d := by simpa [Law.degreeFinset] using hT
  have hdeg : ∀ v, v ≠ h → T.degree v ≤ 1 := by simpa [hdegree] using hd.2.1
  have hpos : 1 ≤ T.degree h := by rw [hdegree, hd.1]; exact hΔ
  have hpart (j : Fin Δ) :
      pathSizes hd T j.succ + T.depth h + 1 = T.depth (hubLeafEquiv hd j).val := by
    have hl := (hubLeafEquiv hd j).property.2
    have hl' : T.degree (hubLeafEquiv hd j).val = 0 :=
      (congrFun hdegree _).trans hl
    have hgt := hub_leaf_depth_gt T h hdeg hpos _ hl'
    rw [pathSizes_succ]
    omega
  have hsum := congrArg (fun f : Fin Δ → ℕ => ∑ j, f j) (funext hpart)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum
  rw [(hubLeafEquiv hd).sum_comp (fun l => T.depth l.val),
    hub_sum_leaf_depth hd hΔ T hT] at hsum
  have hn := hd.delta_lt
  have hΔeq := Nat.sub_add_cancel hΔ
  have hprod := congrArg (fun x => x * T.depth h) hΔeq
  simp only [Nat.add_mul, Nat.one_mul] at hprod
  rw [Fin.sum_univ_succ, pathSizes_zero]
  omega

/-- The size map into the finite stars-and-bars carrier. -/
noncomputable def hubTreeComposition {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (hΔ : 1 ≤ Δ)
    (T : {T : LabeledTree n // T ∈ Law.degreeFinset d}) :
    WeakComposition (Δ + 1) (n - Δ - 1) :=
  ⟨pathSizes hd T.val, sum_pathSizes hd hΔ T.val T.property⟩

/-- The total number of trees has the expected stars-and-bars times factorial
form. This identity alone makes no claim about individual size fibres. -/
theorem card_hub_degreeFinset {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) :
    (Law.degreeFinset d).card =
      (n - Δ - 1).factorial * Fintype.card (WeakComposition (Δ + 1) (n - Δ - 1)) := by
  classical
  have hn := hd.delta_lt
  have hvalid : FoataFuchs.ValidDegree d := by
    have hs := hd.sum_eq (by omega)
    change (∑ v, d v) + 1 = n
    omega
  have hp : (∏ v, (d v).factorial) = Δ.factorial := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ h), hd.1]
    have he : (∏ v ∈ Finset.univ.erase h, (d v).factorial) = 1 := by
      apply Finset.prod_eq_one
      intro v hv
      have hle := hd.2.1 v (Finset.ne_of_mem_erase hv)
      interval_cases d v <;> rfl
    rw [he, one_mul]
  have hcount := FoataFuchs.card_degreeFinset d hvalid
  rw [hp] at hcount
  rw [card_weakComposition]
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos Δ)
  rw [hcount, mul_comm (n - Δ - 1).factorial, Nat.add_choose_mul_factorial_mul_factorial]
  congr 1
  omega

/-- The height formula, stated for any prescribed path-size fibre. -/
theorem height_eq_of_pathSizes_eq {n Δ : ℕ} {d : Fin n → ℕ} {h : Fin n}
    (hd : IsHubDegreeVector d h Δ) (hΔ : 1 ≤ Δ)
    (T : LabeledTree n) (hT : T ∈ Law.degreeFinset d)
    (k : WeakComposition (Δ + 1) (n - Δ - 1)) (hk : pathSizes hd T = k.val) :
    T.height = weakCompositionPathHeight k := by
  simpa only [weakCompositionPathHeight, hk] using height_eq_pathSizes hd hΔ T hT

end CriticalTrees.Optimality
