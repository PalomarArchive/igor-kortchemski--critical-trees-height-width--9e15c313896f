module

public import CriticalTrees.Cauchy.ArtificialExcursion
public import CriticalTrees.Walk.VervaatLaw
public import CriticalTrees.Walk.Path
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Combinatorics of deleting the maximum of a bridge (blueprint Lemma 6)

For `y : Fin m → ℕ` with `∑ y ≤ m` and all `y i < m - ∑ y`, appending the count
`m - ∑ y` gives a bridge of length `m + 1` whose maximum is unique. Its `m + 1` cyclic shifts
are distinct bridges of the same product weight and all have the same Vervaat transform,
namely `artificialWord (m + 1) y`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CriticalTrees.Cauchy

theorem rotate_mem_bridgeWords_aux {x : List ℤ} {n : ℕ} (hx : x ∈ bridgeWords n) (i : ℕ) :
    x.rotate i ∈ bridgeWords n := by
  obtain ⟨hlen, hge, hsum⟩ := hx
  exact ⟨by simp [hlen], fun a ha => hge a (List.mem_rotate.mp ha),
    by rw [(List.rotate_perm x i).sum_eq]; exact hsum⟩

/-- The Vervaat transform is invariant under cyclic rotation of the bridge. -/
theorem vervaatWord_rotate {n : ℕ} (x : bridgeWords n) (j : ℕ) :
    vervaatWord (⟨x.val.rotate j, rotate_mem_bridgeWords_aux x.property j⟩ : bridgeWords n) =
      vervaatWord x := by
  set x' : bridgeWords n := ⟨x.val.rotate j, rotate_mem_bridgeWords_aux x.property j⟩ with hx'
  have hn : 0 < n := Fin.pos (vervaatIndex x')
  have hl : x.val.length = n := x.property.1
  have h1 : vervaatWord x' = x.val.rotate ((j + (vervaatIndex x').val) % n) := by
    unfold vervaatWord
    have : (j + (vervaatIndex x').val) % n = (j + (vervaatIndex x').val) % x.val.length := by
      rw [hl]
    rw [this, List.rotate_mod, ← List.rotate_rotate]
  have hu := exists_unique_rotate_isTreeExcursion x.property
  have hr : (j + (vervaatIndex x').val) % n = (vervaatIndex x).val := by
    apply hu.unique
    · exact ⟨Nat.mod_lt _ hn, by rw [← h1]; exact isTreeExcursion_vervaatWord x'⟩
    · exact ⟨(vervaatIndex x).isLt, isTreeExcursion_vervaatWord x⟩
  rw [h1, hr]
  rfl

theorem stepWord_shift {n : ℕ} [NeZero n] (ω : Fin n → ℕ) (j : Fin n) :
    stepWord (fun i => ω (i + j)) = (stepWord ω).rotate j.val := by
  apply List.ext_getElem
  · simp [stepWord]
  · intro i h1 h2
    simp only [stepWord, List.getElem_ofFn, List.getElem_rotate, List.length_ofFn]
    congr 1

/-- The count appended to `y` to make a bridge of length `m + 1`. -/
def delCount {m : ℕ} (y : Fin m → ℕ) : ℕ := m - ∑ i, y i

/-- `y` has a strictly larger appended count than all its entries (and a valid appended count). -/
def IsGoodDeletion {m : ℕ} (y : Fin m → ℕ) : Prop :=
  ∑ i, y i ≤ m ∧ ∀ i, y i < delCount y

/-- `y` with its appended count. -/
def extCounts {m : ℕ} (y : Fin m → ℕ) : Fin (m + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) y (delCount y)

theorem sum_extCounts {m : ℕ} (y : Fin m → ℕ) (hy : ∑ i, y i ≤ m) :
    ∑ i, extCounts y i = m := by
  rw [Fin.sum_univ_castSucc]
  simp only [extCounts, Fin.snoc_castSucc, Fin.snoc_last, delCount]
  omega

theorem prod_extCounts {m : ℕ} (μ : PMF ℕ) (y : Fin m → ℕ) :
    ∏ i, μ (extCounts y i) = (∏ i, μ (y i)) * μ (delCount y) := by
  rw [Fin.prod_univ_castSucc]
  simp [extCounts]

theorem stepWord_extCounts {m : ℕ} (y : Fin m → ℕ) (hy : ∑ i, y i ≤ m) :
    stepWord (extCounts y) = stepWord y ++ [-1 - (stepWord y).sum] := by
  have hs : (stepWord y).sum = ((∑ i, y i : ℕ) : ℤ) - m := by
    simp [stepWord, List.sum_ofFn, Finset.sum_sub_distrib]
  have hlast : ((delCount y : ℕ) : ℤ) - 1 = -1 - (stepWord y).sum := by
    rw [hs]
    unfold delCount
    push_cast [Nat.cast_sub hy]
    ring
  show List.ofFn (fun i => (extCounts y i : ℤ) - 1) = _
  rw [List.ofFn_succ', List.concat_eq_append]
  congr 1
  · simp [extCounts, stepWord]
  · simp [extCounts, hlast]

theorem extCounts_shift_mem_bridges {m : ℕ} (y : Fin m → ℕ) (hy : ∑ i, y i ≤ m)
    (j : Fin (m + 1)) : (fun i => extCounts y (i + j)) ∈ countBridges (m + 1) := by
  show ∑ i, extCounts y (i + j) + 1 = m + 1
  rw [Fintype.sum_equiv (Equiv.addRight j) (fun i => extCounts y (i + j)) (extCounts y)
    (fun _ => rfl), sum_extCounts y hy]

theorem artificialWord_eq_vervaatWord_ext {m : ℕ} (y : Fin m → ℕ) (hy : ∑ i, y i ≤ m) :
    artificialWord (m + 1) y =
      vervaatWord (⟨stepWord (extCounts y), (stepWord_mem_bridgeWords_iff _).mpr
        (by show ∑ i, extCounts y i + 1 = m + 1; rw [sum_extCounts y hy])⟩ : bridgeWords (m + 1)) := by
  have hb : stepWord y ++ [-1 - (stepWord y).sum] ∈ bridgeWords (m + 1) := by
    rw [← stepWord_extCounts y hy]
    exact (stepWord_mem_bridgeWords_iff _).mpr
      (by show ∑ i, extCounts y i + 1 = m + 1; rw [sum_extCounts y hy])
  unfold artificialWord
  simp only [hb, ↓reduceDIte]
  congr 1
  exact Subtype.ext (stepWord_extCounts y hy).symm

theorem shift_mem_vervaatEvent_iff {m : ℕ} (y : Fin m → ℕ) (hy : ∑ i, y i ≤ m)
    (j : Fin (m + 1)) (A : Set (List ℤ)) :
    (fun i => extCounts y (i + j)) ∈ vervaatEvent (m + 1) A ↔ artificialWord (m + 1) y ∈ A := by
  have hmem := (stepWord_mem_bridgeWords_iff _).mpr (extCounts_shift_mem_bridges y hy j)
  have hext : stepWord (extCounts y) ∈ bridgeWords (m + 1) :=
    (stepWord_mem_bridgeWords_iff _).mpr
      (by show ∑ i, extCounts y i + 1 = m + 1; rw [sum_extCounts y hy])
  have hv : vervaatWord (⟨stepWord (fun i => extCounts y (i + j)), hmem⟩ : bridgeWords (m + 1)) =
      artificialWord (m + 1) y := by
    rw [artificialWord_eq_vervaatWord_ext y hy, ← vervaatWord_rotate ⟨_, hext⟩ j.val]
    congr 1
    exact Subtype.ext (stepWord_shift _ j)
  constructor
  · rintro ⟨h, hA⟩
    rwa [← hv]
  · intro hA
    exact ⟨hmem, by rwa [hv]⟩

theorem extCounts_shift_injective {m : ℕ} {y y' : Fin m → ℕ} {j j' : Fin (m + 1)}
    (hy : IsGoodDeletion y) (hy' : IsGoodDeletion y')
    (h : (fun i => extCounts y (i + j)) = fun i => extCounts y' (i + j')) :
    y = y' ∧ j = j' := by
  have key : ∀ (z : Fin m → ℕ) (k : Fin (m + 1)), IsGoodDeletion z →
      ∀ i : Fin (m + 1), i ≠ Fin.last m - k →
        extCounts z (i + k) < extCounts z (Fin.last m - k + k) := by
    intro z k hz i hi
    rw [sub_add_cancel]
    have hne : i + k ≠ Fin.last m := by
      intro hh
      apply hi
      exact eq_sub_of_add_eq hh
    rcases Fin.eq_castSucc_or_eq_last (i + k) with ⟨t, ht⟩ | ht
    · rw [ht]
      simpa [extCounts] using hz.2 t
    · exact absurd ht hne
  have hjj : j = j' := by
    by_contra hne
    have hne' : Fin.last m - j ≠ Fin.last m - j' := fun hh => hne (sub_right_injective hh)
    have h1 := key y j hy (Fin.last m - j') (fun hh => hne' hh.symm)
    have h2 := key y' j' hy' (Fin.last m - j) hne'
    have e1 : extCounts y (Fin.last m - j' + j) = extCounts y' (Fin.last m - j' + j') :=
      congrFun h (Fin.last m - j')
    have e2 : extCounts y (Fin.last m - j + j) = extCounts y' (Fin.last m - j + j') :=
      congrFun h (Fin.last m - j)
    omega
  subst hjj
  refine ⟨?_, rfl⟩
  have hext : extCounts y = extCounts y' := by
    funext k
    have := congrFun h (k - j)
    simpa using this
  funext t
  have := congrFun hext (Fin.castSucc t)
  simpa [extCounts] using this

/-- Lower bound of the bridge mass of a Vervaat event by the `m + 1`-fold cyclic-preimage mass
of the good deletions. -/
theorem tsum_good_deletion_le (μ : PMF ℕ) (m : ℕ) (A : Set (List ℤ)) :
    ∑' y : Fin m → ℕ,
        Set.indicator {y | IsGoodDeletion y ∧ artificialWord (m + 1) y ∈ A}
          (fun y => ((m + 1 : ℕ) : ℝ≥0∞) * (μ (delCount y) * ∏ i, μ (y i))) y ≤
      ∑' ω : Fin (m + 1) → ℕ,
        Set.indicator (countBridges (m + 1) ∩ vervaatEvent (m + 1) A)
          (fun ω => ∏ i, μ (ω i)) ω := by
  classical
  let e : ↥{p : (Fin m → ℕ) × Fin (m + 1) | IsGoodDeletion p.1} → (Fin (m + 1) → ℕ) :=
    fun p i => extCounts p.1.1 (i + p.1.2)
  have he : Function.Injective e := by
    intro p q h
    obtain ⟨h1, h2⟩ := extCounts_shift_injective p.2 q.2 h
    exact Subtype.ext (Prod.ext h1 h2)
  refine le_trans (le_of_eq ?_) (ENNReal.tsum_comp_le_tsum_of_injective he _)
  have hf : ∀ p : ↥{p : (Fin m → ℕ) × Fin (m + 1) | IsGoodDeletion p.1},
      Set.indicator (countBridges (m + 1) ∩ vervaatEvent (m + 1) A)
          (fun ω : Fin (m + 1) → ℕ => ∏ i, μ (ω i)) (e p) =
        if artificialWord (m + 1) p.1.1 ∈ A then
          (∏ i, μ (p.1.1 i)) * μ (delCount p.1.1) else 0 := by
    intro p
    have hy := p.2.1
    have hmem : e p ∈ countBridges (m + 1) := extCounts_shift_mem_bridges _ hy _
    have hprod : ∏ i, μ (e p i) = (∏ i, μ (p.1.1 i)) * μ (delCount p.1.1) := by
      rw [← prod_extCounts]
      exact Fintype.prod_equiv (Equiv.addRight p.1.2) _ _ (fun _ => rfl)
    by_cases hA : artificialWord (m + 1) p.1.1 ∈ A
    · have hE : e p ∈ countBridges (m + 1) ∩ vervaatEvent (m + 1) A :=
        ⟨hmem, (shift_mem_vervaatEvent_iff _ hy _ A).mpr hA⟩
      rw [Set.indicator_of_mem hE]
      simp only [hA, ↓reduceIte]
      exact hprod
    · have hE : e p ∉ countBridges (m + 1) ∩ vervaatEvent (m + 1) A :=
        fun h => hA ((shift_mem_vervaatEvent_iff _ hy _ A).mp h.2)
      rw [Set.indicator_of_notMem hE]
      simp only [hA, ↓reduceIte]
  simp_rw [hf]
  rw [tsum_subtype {p : (Fin m → ℕ) × Fin (m + 1) | IsGoodDeletion p.1}
    (fun p => if artificialWord (m + 1) p.1 ∈ A then
      (∏ i, μ (p.1 i)) * μ (delCount p.1) else 0), ENNReal.tsum_prod']
  refine tsum_congr fun y => ?_
  simp only [tsum_fintype]
  by_cases h1 : IsGoodDeletion y <;> by_cases h2 : artificialWord (m + 1) y ∈ A <;>
    simp [Set.indicator, h1, h2, mul_comm]

end CriticalTrees.Cauchy
