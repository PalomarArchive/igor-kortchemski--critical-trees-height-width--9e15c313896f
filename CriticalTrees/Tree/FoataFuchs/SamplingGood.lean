module

public import CriticalTrees.Tree.FoataFuchs.SamplingLaw

/-! # The exact conditional mass of a good word position -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

noncomputable def goodLabels (d : Fin n → ℕ) (K : ℕ) (p : List (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => d i ≤ K ∧ i ∉ p)

theorem isRepeat_iff_mem_prefix (d : Fin n → ℕ) (p : List (Fin n))
    (w : WordSpace d) (hw : w ∈ prefixEvent d p)
    (k : Fin (n - 1)) (hk : k.val = p.length) :
    IsRepeat w.val k ↔ w.val k ∈ p := by
  change (List.ofFn w.val).take p.length = p at hw
  rw [← hw, List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j, hj, heq⟩
    refine ⟨j.val, ?_, ?_⟩
    · simp only [List.length_ofFn]
      omega
    · simpa only [List.getElem_ofFn] using heq
  · rintro ⟨j, hj, heq⟩
    have hjn : j < n - 1 := by
      simp only [List.length_ofFn] at hj
      omega
    refine ⟨⟨j, hjn⟩, ?_, ?_⟩
    · change j < k.val
      omega
    · simpa only [List.getElem_ofFn] using heq

theorem cond_uniformWordLaw_good (d : Fin n → ℕ) (hd : ValidDegree d) (K : ℕ)
    (p : List (Fin n)) (k : Fin (n - 1)) (hk : k.val = p.length)
    (hp : 0 < uniformWordLaw d (prefixEvent d p)) :
    ProbabilityTheory.cond (uniformWordLaw d) (prefixEvent d p) {w | GoodPosition d K w k} =
      ((∑ i ∈ goodLabels d K p, d i : ℕ) : ℝ≥0∞) /
        ((n - 1 - p.length : ℕ) : ℝ≥0∞) := by
  have heq : prefixEvent d p ∩ {w | GoodPosition d K w k} =
      prefixEvent d p ∩ {w | w.val k ∈ goodLabels d K p} := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hw, hg⟩
      exact ⟨hw, by simpa [goodLabels, GoodPosition,
        isRepeat_iff_mem_prefix d p w hw k hk] using hg⟩
    · rintro ⟨hw, hg⟩
      exact ⟨hw, by simpa [goodLabels, GoodPosition,
        isRepeat_iff_mem_prefix d p w hw k hk] using hg⟩
  have hcond : ProbabilityTheory.cond (uniformWordLaw d) (prefixEvent d p)
      {w | GoodPosition d K w k} =
      ProbabilityTheory.cond (uniformWordLaw d) (prefixEvent d p)
        {w | w.val k ∈ goodLabels d K p} := by
    rw [ProbabilityTheory.cond_apply (Set.to_countable _).measurableSet,
      ProbabilityTheory.cond_apply (Set.to_countable _).measurableSet, heq]
  rw [hcond]
  have hunion : {w : WordSpace d | w.val k ∈ goodLabels d K p} =
      ⋃ i ∈ goodLabels d K p, {w : WordSpace d | w.val k = i} := by ext w; simp
  rw [hunion, measure_biUnion_finset]
  · simp_rw [cond_uniformWordLaw_coordinate d hd p k hk hp]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Nat.cast_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hnot : i ∉ p := (Finset.mem_filter.mp hi).2.2
    simp [List.count_eq_zero.mpr hnot]
  · intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro w hi hj
    exact hij (hi.symm.trans hj)
  · intro i _
    exact (Set.to_countable _).measurableSet

end CriticalTrees.FoataFuchs
