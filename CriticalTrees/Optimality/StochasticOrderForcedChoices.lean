module

public import CriticalTrees.Optimality.StochasticOrderFiberCounts

/-! # Complementing the forced connecting component -/

@[expose] public section

namespace CriticalTrees.Optimality

theorem forced_subset_complement_count {α : Type*} [DecidableEq α]
    (s : Finset α) {r : α} (hr : r ∈ s) {k : ℕ} (hk : k ≤ s.card)
    (p : Finset α → Prop) [DecidablePred p] :
    ((((s.powersetCard k).filter (fun A => r ∈ A)).filter (fun A => p (s \ A))).card) =
      (((s.erase r).powersetCard (s.card - k)).filter p).card := by
  classical
  apply Finset.card_bij (fun A _ => s \ A)
  · intro A hA
    obtain ⟨hA, hp⟩ := Finset.mem_filter.mp hA
    obtain ⟨hA, hrA⟩ := Finset.mem_filter.mp hA
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hA
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, hp⟩
    · exact Finset.subset_erase.mpr ⟨Finset.sdiff_subset, by simp [hrA]⟩
    · rw [Finset.card_sdiff_of_subset hsub, hcard]
  · intro A hA B hB heq
    have hsubA := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1).1
    have hsubB := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1).1
    have hh := congrArg (fun C => s \ C) heq
    simpa only [Finset.sdiff_sdiff_eq_self hsubA, Finset.sdiff_sdiff_eq_self hsubB] using hh
  · intro B hB
    obtain ⟨hB, hpB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hB
    have hsub' : B ⊆ s := fun v hv => Finset.mem_of_mem_erase (hsub hv)
    have hrB : r ∉ B := (Finset.subset_erase.mp hsub).2
    have hdouble := Finset.sdiff_sdiff_eq_self hsub'
    refine ⟨s \ B, ?_, hdouble⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩,
      Finset.mem_sdiff.mpr ⟨hr, hrB⟩⟩, ?_⟩
    · rw [Finset.card_sdiff_of_subset hsub', hcard, Nat.sub_sub_self hk]
    · rwa [hdouble]

theorem degreeCutChoices_complement_count {n : ℕ} (T : LabeledTree n) (i j : Fin n)
    (hi : cutAnchor T i j i = T.root) (hj : cutAnchor T i j j ≠ T.root)
    {k : ℕ} (hk : k ≤ (cutSet T i j).card)
    (p : Finset (Fin n) → Prop) [DecidablePred p] :
    ((degreeCutChoices T i j k).filter (fun A => p (cutSet T i j \ A))).card =
      ((((cutSet T i j).erase (cutAnchor T i j j)).powersetCard
        ((cutSet T i j).card - k)).filter p).card := by
  rw [degreeCutChoices_caseB T i j k hi hj]
  exact forced_subset_complement_count _ ((cutAnchor_boundary T i j j).resolve_left hj) hk p

end CriticalTrees.Optimality
