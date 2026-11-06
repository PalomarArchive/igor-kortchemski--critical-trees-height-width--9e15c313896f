module

public import CriticalTrees.Tree.FoataFuchs.EncodeInverse
public import CriticalTrees.Tree.FoataFuchs.PathEdges
public import Mathlib.Data.List.Induction

/-! # Genuine downward paths are the unique suffixes of actual root paths -/

@[expose] public section

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

private theorem zip_tail_append_last {α : Type*} (P : List α) (hP : P ≠ []) (x : α) :
    (P ++ [x]).zip (P ++ [x]).tail = P.zip P.tail ++ [(P.getLast hP, x)] := by
  induction P with
  | nil => contradiction
  | cons a P ih =>
    cases P with
    | nil => simp
    | cons b P =>
      simp only [List.cons_append, List.tail_cons, List.zip_cons_cons]
      congr 1
      exact ih (by simp)

theorem downward_path_data (T : LabeledTree n) (P : List (Fin n)) :
    ∀ leaf : Fin n, P ≠ [] → P.getLast? = some leaf →
      (∀ u v, (u, v) ∈ P.zip P.tail → v ≠ T.root ∧ T.parent v = u) →
      (∃ R : List (Fin n), rootPath T leaf = R ++ P) ∧
        P.tail.map T.parent ++ [leaf] = P := by
  induction P using List.reverseRecOn with
  | nil => intro leaf hP; exact False.elim (hP rfl)
  | append_singleton P x ih =>
    intro leaf hP hlast hedges
    have hx : x = leaf := Option.some.inj (List.getLast?_concat.symm.trans hlast)
    subst leaf
    by_cases hp : P = []
    · subst P
      constructor
      · by_cases hxroot : x = T.root
        · subst x
          exact ⟨[], by simp⟩
        · exact ⟨rootPath T (T.parent x), rootPath_eq_parent_append T x hxroot⟩
      · rfl
    · have hzip := zip_tail_append_last P hp x
      have hlastedge : x ≠ T.root ∧ T.parent x = P.getLast hp := by
        apply hedges
        rw [hzip]
        exact List.mem_append_right _ (by simp)
      have hp_edges : ∀ u v, (u, v) ∈ P.zip P.tail → v ≠ T.root ∧ T.parent v = u := by
        intro u v huv
        apply hedges
        rw [hzip]
        exact List.mem_append_left _ huv
      have hp_last : P.getLast? = some (T.parent x) := by
        rw [hlastedge.2, List.getLast?_eq_getLast_of_ne_nil hp]
      obtain ⟨⟨R, hR⟩, hparents⟩ := ih (T.parent x) hp hp_last hp_edges
      constructor
      · refine ⟨R, ?_⟩
        rw [rootPath_eq_parent_append T x hlastedge.1, hR, List.append_assoc]
      · rw [List.tail_append_singleton_of_ne_nil hp, List.map_append, List.map_singleton,
          hparents]

theorem downward_edges_of_prefix {T : LabeledTree n} {P W : List (Fin n)}
    (hprefix : P <+: W)
    (hW : ∀ u v, (u, v) ∈ W.zip W.tail → v ≠ T.root ∧ T.parent v = u) :
    ∀ u v, (u, v) ∈ P.zip P.tail → v ≠ T.root ∧ T.parent v = u := by
  intro u v huv
  obtain ⟨i, hi, hiu, hiv⟩ := mem_zip_tail_iff_getElem.mp huv
  apply hW
  apply mem_zip_tail_iff_getElem.mpr
  refine ⟨i, by have := hprefix.length_le; omega, ?_, ?_⟩
  · exact (hprefix.getElem (i := i) (by omega)).symm.trans hiu
  · exact (hprefix.getElem (i := i + 1) hi).symm.trans hiv

/-- An earlier root-path prefix before a known vertex consists of its ancestors. -/
theorem mem_prefix_rootPath (T : LabeledTree n) (leaf a u : Fin n)
    (R Q : List (Fin n)) (hpath : rootPath T leaf = R ++ (a :: Q)) (hu : u ∈ R) :
    u ∈ rootPath T a := by
  have hprefix : R ++ [a] <+: rootPath T leaf := by
    refine ⟨Q, ?_⟩
    rw [hpath]
    simp only [List.append_assoc, List.singleton_append]
  have hedges := downward_edges_of_prefix hprefix (rootPath_edge T leaf)
  obtain ⟨⟨R', hR'⟩, _⟩ := downward_path_data T (R ++ [a]) a (by simp)
    List.getLast?_concat hedges
  rw [hR']
  exact List.mem_append_right _ (List.mem_append_left _ hu)

/-- Any actual path starting in an ancestor-closed explored set and continuing
only through fresh vertices is precisely the source encoder's fresh suffix. -/
theorem fresh_suffix_of_downward_path (T : LabeledTree n) (S : Finset (Fin n))
    (hclosed : ∀ v ∈ S, T.parent v ∈ S) (a leaf : Fin n) (Q : List (Fin n))
    (ha : a ∈ S) (hfresh : ∀ v ∈ Q, v ∉ S)
    (hlast : (a :: Q).getLast? = some leaf)
    (hedges : ∀ u v, (u, v) ∈ (a :: Q).zip (a :: Q).tail →
      v ≠ T.root ∧ T.parent v = u) :
    (rootPath T leaf).filter (fun v => decide (v ∉ S)) = Q ∧
      Q.map T.parent ++ [leaf] = a :: Q := by
  obtain ⟨⟨R, hpath⟩, hparents⟩ := downward_path_data T (a :: Q) leaf (by simp) hlast hedges
  have hRseen : ∀ v ∈ R, v ∈ S := by
    intro v hv
    have hancestor := mem_prefix_rootPath T leaf a v R Q hpath hv
    obtain ⟨k, _, hk⟩ := (mem_rootPath_iff T a v).mp hancestor
    have hiter : ∀ k : ℕ, T.parent^[k] a ∈ S := by
      intro k
      induction k with
      | zero => exact ha
      | succ k ih => rw [Function.iterate_succ_apply']; exact hclosed _ ih
    exact hk ▸ hiter k
  have hfilterR : R.filter (fun v => decide (v ∉ S)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v hv
    simp only [decide_eq_true_eq, not_not]
    exact hRseen v hv
  have hfilterQ : Q.filter (fun v => decide (v ∉ S)) = Q := by
    apply List.filter_eq_self.mpr
    intro v hv
    exact decide_eq_true (hfresh v hv)
  constructor
  · rw [hpath, List.filter_append, hfilterR]
    simp only [List.filter_cons, ha, not_true_eq_false, decide_false, Bool.false_eq_true,
      ite_false, hfilterQ, List.nil_append]
  · exact hparents

/-- Exploring such a source path adds exactly the same actual vertices as
exploring its full root path; the omitted root prefix was already explored. -/
theorem seen_union_rootPath_eq_path (T : LabeledTree n) (S : Finset (Fin n))
    (hclosed : ∀ v ∈ S, T.parent v ∈ S) (a leaf : Fin n) (Q : List (Fin n))
    (ha : a ∈ S) (hfresh : ∀ v ∈ Q, v ∉ S)
    (hlast : (a :: Q).getLast? = some leaf)
    (hedges : ∀ u v, (u, v) ∈ (a :: Q).zip (a :: Q).tail →
      v ≠ T.root ∧ T.parent v = u) :
    S ∪ (rootPath T leaf).toFinset = S ∪ (a :: Q).toFinset := by
  have hfilter := (fresh_suffix_of_downward_path T S hclosed a leaf Q ha hfresh hlast hedges).1
  have hQ : ∀ v, v ∈ Q ↔ v ∈ rootPath T leaf ∧ v ∉ S := by
    intro v
    rw [← hfilter]
    simp only [List.mem_filter, decide_eq_true_eq]
  ext v
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons]
  constructor
  · rintro (hs | hp)
    · exact Or.inl hs
    · by_cases hs : v ∈ S
      · exact Or.inl hs
      · exact Or.inr (Or.inr ((hQ v).mpr ⟨hp, hs⟩))
  · rintro (hs | (hva | hq))
    · exact Or.inl hs
    · exact Or.inl (hva.symm ▸ ha)
    · exact Or.inr ((hQ v).mp hq).1

end CriticalTrees.FoataFuchs
