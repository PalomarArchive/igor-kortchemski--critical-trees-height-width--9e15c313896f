module

public import CriticalTrees.Cauchy.MarkedForestHub
public import CriticalTrees.Cauchy.MarkedForestComponents

/-! # The ordered forests at the artificial jump

The source's first minimum is over all times `0,...,xs.length`. On strict
artificial-jump dominance the marked vertex is the hub. The suffix after its
increment consists of its child forest followed by its ancestral right forest.

Coverage at this worker handoff: blueprint Lemma 15 is proved in its deterministic
ordered-forest form, including the corrected height sandwich imported from
Tree/SideForests; the good-event hub identification and cyclic invariance are
proved in MarkedForestHub. The excursion/forest coding is explicit and verified.
Blueprint Lemma 11 is proved in the later module MarkedForestHubDepth, using
Le Gall's general DFS height formula from MarkedForestDFSHeight and the
word-algebra helpers in Tree/HeightFormula. No probabilistic conclusion or
complete C05/C10 coverage is claimed.
The source blueprint and its independent research audit were reused; independent
review of these exact elaborated exports is left to the Claude coordinator.
Only owned Lean files were edited, so FORMALIZATION_REPORT.md was not changed.
-/

@[expose] public section
namespace CriticalTrees
namespace PlaneTree

/-- The DFS increments strictly before a marked vertex. -/
def beforeWord : PlaneTree → List ℕ → List ℤ
  | _, [] => []
  | t, i :: v => ((t.rootDegree : ℤ) - 1) ::
      (PlaneForest.increments (t.children.take i) ++
        ((t.children[i]?).map (fun s => beforeWord s v)).getD [])

/-- The word after a vertex consists of its fringe and then its right forest. -/
theorem increments_split_at_vertex {t s : PlaneTree} {v : List ℕ}
    (hv : t.fringe? v = some s) :
    t.increments = t.beforeWord v ++ s.increments ++
      PlaneForest.increments (t.rightSideForest v) := by
  induction v generalizing t with
  | nil =>
    have ht : t = s := Option.some.inj hv
    simp [ht, beforeWord, rightSideForest, PlaneForest.increments]
  | cons i v ih =>
    cases hc : t.children[i]? with
    | none => simp [hc] at hv
    | some a =>
      have ha : a.fringe? v = some s := by simpa [hc] using hv
      have hi : i < t.children.length := (List.getElem?_eq_some_iff.mp hc).1
      have he : t.children = t.children.take i ++ a :: t.children.drop (i + 1) := by
        have hh := List.take_append_drop (i + 1) t.children
        rw [List.take_succ_eq_append_getElem hi] at hh
        have hget : t.children[i] = a := by simpa [hi] using hc
        simpa [hget, List.append_assoc] using hh.symm
      have hinc : t.increments = ((t.rootDegree : ℤ) - 1) ::
          (PlaneForest.increments (t.children.take i) ++ a.increments ++
            PlaneForest.increments (t.children.drop (i + 1))) := by
        have hn := PlaneTree.increments_node t.children
        rw [node_children] at hn
        change t.increments = ((t.rootDegree : ℤ) - 1) :: PlaneForest.increments t.children at hn
        rw [hn]
        congr 1
        conv_lhs => rw [he]
        simp [PlaneForest.increments, List.append_assoc]
      rw [hinc, ih ha]
      simp [beforeWord, rightSideForest, hc, PlaneForest.increments_append, List.append_assoc]

/-- Expose the marked step itself, retaining the two ordered forests after it. -/
theorem increments_split_at_vertex_step {t s : PlaneTree} {v : List ℕ}
    (hv : t.fringe? v = some s) :
    t.increments = t.beforeWord v ++ ((s.rootDegree : ℤ) - 1) ::
      PlaneForest.increments (s.children ++ t.rightSideForest v) := by
  have hn := PlaneTree.increments_node s.children
  rw [node_children] at hn
  change s.increments = ((s.rootDegree : ℤ) - 1) :: PlaneForest.increments s.children at hn
  rw [increments_split_at_vertex hv, hn]
  simp [PlaneForest.increments_append, List.append_assoc]

end PlaneTree
namespace Cauchy

/-- The earliest global minimum of the finite walk, including its endpoint. -/
def IsFirstMinimum (xs : List ℤ) (r : ℕ) : Prop :=
  r ≤ xs.length ∧ (∀ i < r, (xs.take r).sum < (xs.take i).sum) ∧
    ∀ i ≤ xs.length, (xs.take r).sum ≤ (xs.take i).sum

/-- The Vervaat word consists of the tail, artificial jump, then the minimum prefix. -/
theorem markedBridge_vervaat_split {xs : List ℤ} (hge : ∀ x ∈ xs, -1 ≤ x)
    (hs : xs.sum < -1) {r : ℕ} (hr : IsFirstMinimum xs r) :
    vervaatWord (markedBridge xs hge (by omega)) =
      xs.drop r ++ [-1 - xs.sum] ++ xs.take r := by
  have hbr := (markedBridge xs hge (by omega : xs.sum ≤ 0)).property
  have hexc : IsTreeExcursion ((markedBridge xs hge (by omega)).val.rotate r) := by
    apply (isTreeExcursion_rotate_iff hbr (by simpa using Nat.lt_succ_of_le hr.1)).mpr
    constructor
    · intro j hj
      have h := hr.2.1 j hj
      have hjl : j ≤ xs.length := by have := hr.1; omega
      change ((xs ++ [-1 - xs.sum]).take r).sum + 1 ≤
        ((xs ++ [-1 - xs.sum]).take j).sum
      rw [List.take_append_of_le_length hr.1, List.take_append_of_le_length hjl]
      omega
    · intro j _ hj
      have hj' : j ≤ xs.length := by simpa using Nat.le_of_lt_succ hj
      simpa only [markedBridge, List.take_append_of_le_length hr.1,
        List.take_append_of_le_length hj'] using hr.2.2 j hj'
  have he : (vervaatIndex (markedBridge xs hge (by omega))).val = r :=
    (exists_unique_rotate_isTreeExcursion hbr).unique
      ⟨(vervaatIndex _).isLt, isTreeExcursion_vervaatWord _⟩
      ⟨by simpa using Nat.lt_succ_of_le hr.1, hexc⟩
  rw [vervaatWord, he]
  simp only [markedBridge]
  rw [List.rotate_eq_drop_append_take (by simp; omega),
    List.drop_append_of_le_length hr.1, List.take_append_of_le_length hr.1]

/-- A step absent from the surrounding words uniquely separates a concatenation. -/
private theorem suffix_eq_of_unique_separator {α : Type*} [DecidableEq α]
    {a b c d : List α} {z : α} (ha : z ∉ a) (hb : z ∉ b)
    (h : a ++ z :: b = c ++ z :: d) : b = d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => simpa using h
    | cons x c =>
      have hx : z = x := List.cons.inj h |>.1
      have he := (List.cons.inj h).2
      have hz : z ∈ b := by rw [he]; simp
      exact False.elim (hb hz)
  | cons x a ih =>
    cases c with
    | nil =>
      have hx : x = z := List.cons.inj h |>.1
      simp [hx] at ha
    | cons y c =>
      obtain ⟨hxy, htail⟩ := List.cons.inj h
      subst y
      exact ih (fun hz => ha (List.mem_cons_of_mem _ hz)) htail

/-- Ordered deterministic decomposition at the artificial hub. The canonical
forest is stopped at the first global minimum; its first `D` components are
exactly the hub children, and the remaining components are its right forest. -/
theorem markedTree_forests {xs : List ℤ} (hge : ∀ x ∈ xs, -1 ≤ x)
    (hs : xs.sum < -1) (hsmall : ∀ x ∈ xs, x + 1 < -xs.sum)
    {r : ℕ} (hr : IsFirstMinimum xs r) {t : PlaneTree}
    (ht : PlaneTree.ofIncrements? (vervaatWord (markedBridge xs hge (by omega))) = some t) :
    let D := (-xs.sum).toNat
    let M := (-(xs.take r).sum).toNat
    ∃ s ts, t.fringe? t.hub = some s ∧ s.rootDegree = D ∧
      firstPassage xs M = r ∧ firstPassageForest? xs M = some ts ∧
      ts.length = M ∧ PlaneForest.increments ts = xs.take r ∧
      s.children = ts.take D ∧ t.rightSideForest t.hub = ts.drop D ∧
      t.childMaxHeight t.hub = PlaneForest.height (ts.take D) ∧
      t.rightSideHeight t.hub = PlaneForest.height (ts.drop D) ∧
      ∀ k (hk : k < ts.length), excursionTree? xs k = some ts[k] := by
  dsimp only
  obtain ⟨s, hfr⟩ := (PlaneTree.hub_spec t).1
  have hhub := markedTree_hub hge hs hsmall ht
  have hdeg : s.rootDegree = (-xs.sum).toNat := by
    simpa [PlaneTree.degreeAt, hfr] using hhub.1
  have hnat : ((-xs.sum).toNat : ℤ) = -xs.sum := Int.toNat_of_nonneg (by omega)
  have hstep : (s.rootDegree : ℤ) - 1 = -1 - xs.sum := by rw [hdeg, hnat]; omega
  have hsplit := PlaneTree.increments_split_at_vertex_step hfr
  rw [PlaneTree.increments_ofIncrements? ht, markedBridge_vervaat_split hge hs hr,
    hstep] at hsplit
  have hsep : xs.drop r ++ (-1 - xs.sum) :: xs.take r =
      t.beforeWord t.hub ++ (-1 - xs.sum) ::
        PlaneForest.increments (s.children ++ t.rightSideForest t.hub) := by
    simpa [List.append_assoc] using hsplit
  have hno : ∀ x ∈ xs, x ≠ -1 - xs.sum := by
    intro x hx
    have := hsmall x hx
    omega
  have hcode : PlaneForest.increments (s.children ++ t.rightSideForest t.hub) = xs.take r := by
    symm
    apply suffix_eq_of_unique_separator
      (fun h => hno _ (List.mem_of_mem_drop h) rfl)
      (fun h => hno _ (List.mem_of_mem_take h) rfl) hsep
  have hmin : (xs.take r).sum ≤ xs.sum := by simpa using hr.2.2 xs.length le_rfl
  have hM : (((-(xs.take r).sum).toNat : ℕ) : ℤ) = -(xs.take r).sum :=
    Int.toNat_of_nonneg (by omega)
  have hpass : firstPassage xs (-(xs.take r).sum).toNat = r := by
    apply firstPassage_eq_of_firstHit
    · rw [hM]; omega
    · intro i hi; rw [hM]; have := hr.2.1 i hi; omega
  have hlen : (s.children ++ t.rightSideForest t.hub).length = (-(xs.take r).sum).toNat := by
    have hh := congrArg List.sum hcode
    rw [PlaneForest.sum_increments] at hh
    omega
  have hdlen : s.children.length = (-xs.sum).toNat := hdeg
  refine ⟨s, s.children ++ t.rightSideForest t.hub, hfr, hdeg, hpass, ?_, hlen,
    hcode, ?_, ?_, ?_, ?_, ?_⟩
  · rw [firstPassageForest?, hpass, ← hcode]
    exact PlaneForest.ofIncrements?_increments _
  · rw [← hdlen, List.take_left]
  · rw [← hdlen, List.drop_left]
  · simp [PlaneTree.childMaxHeight, hfr, ← hdlen]
  · simp [PlaneTree.rightSideHeight, ← hdlen]
  · intro k hk
    have hslevel : (xs.take r).sum ≤ -((k + 1 : ℕ) : ℤ) := by rw [hlen] at hk; omega
    rw [← excursionTree_take hge hr.1 hslevel, ← hcode]
    exact excursionTree_increments _ hk

end Cauchy
end CriticalTrees
