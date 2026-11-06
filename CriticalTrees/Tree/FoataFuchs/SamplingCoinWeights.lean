module

public import CriticalTrees.Tree.FoataFuchs.WordObservations

/-! # The actual adapted thinning weights for word prefixes -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators Classical

namespace CriticalTrees.FoataFuchs

variable {n L : ℕ}

def initialWordIndex (hL : L ≤ n - 1) (j : Fin L) : Fin (n - 1) :=
  ⟨j.val, Nat.lt_of_lt_of_le j.isLt hL⟩

noncomputable def observedHeadWeight (d : Fin n → ℕ) (K : ℕ) (hL : L ≤ n - 1)
    (r : ℝ≥0) (j : Fin L) (w : WordSpace d) : ℝ≥0 :=
  Probability.thinnedHeadWeight
    (prefixFinset d (List.ofFn (wordObservation d j.val (by omega) w)))
    (fun x => GoodPosition d K x (initialWordIndex hL j)) r w

theorem prefix_goodFraction_bound (d : Fin n → ℕ) (hd : ValidDegree d)
    (K : ℕ) (β δ : ℝ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hmass : (∑ i : Fin n, if K < d i then (d i : ℝ) else 0) ≤ β * n)
    (hL : L ≤ n - 1) (hLδ : (L : ℝ) ≤ δ * n) (r : ℝ≥0)
    (hr : (r : ℝ) ≤ 1 - β / (1 - δ) - δ * K / (1 - δ))
    (j : Fin L) (b : Fin j.val → Fin n)
    (hF : (prefixFinset d (List.ofFn b)).Nonempty) :
    r ≤ Probability.goodFraction (prefixFinset d (List.ofFn b))
      (fun w => GoodPosition d K w (initialWordIndex hL j)) := by
  obtain ⟨w, hw⟩ := hF
  have hp := prefixEvent_pos_of_mem d (List.ofFn b) w ((mem_prefixFinset _ _ _).mp hw)
  have hpos : ((initialWordIndex hL j).val + 1 : ℝ) ≤ δ * n := by
    have hj : j.val + 1 ≤ L := j.isLt
    exact le_trans (by exact_mod_cast hj) hLδ
  rw [goodFraction_prefix_eq_cond d K (List.ofFn b) (initialWordIndex hL j) hp]
  exact_mod_cast hr.trans (cond_uniformWordLaw_good_lower_bound d hd K β δ hβ hδ hδ1
    hmass (List.ofFn b) (initialWordIndex hL j) (by simp [initialWordIndex]) hpos hp)

theorem observedHeadWeight_le_one (d : Fin n → ℕ) (hd : ValidDegree d)
    (K : ℕ) (β δ : ℝ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hmass : (∑ i : Fin n, if K < d i then (d i : ℝ) else 0) ≤ β * n)
    (hL : L ≤ n - 1) (hLδ : (L : ℝ) ≤ δ * n) (r : ℝ≥0)
    (hr : (r : ℝ) ≤ 1 - β / (1 - δ) - δ * K / (1 - δ))
    (j : Fin L) (w : WordSpace d) : observedHeadWeight d K hL r j w ≤ 1 := by
  apply Probability.thinnedHeadWeight_le_one
  apply prefix_goodFraction_bound d hd K β δ hβ hδ hδ1 hmass hL hLδ r hr
  refine ⟨w, ?_⟩
  exact (wordObservation_eq_iff d j.val (by omega) w _).mp rfl

theorem observedHeadWeight_balance (d : Fin n → ℕ) (hd : ValidDegree d)
    (K : ℕ) (β δ : ℝ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hmass : (∑ i : Fin n, if K < d i then (d i : ℝ) else 0) ≤ β * n)
    (hL : L ≤ n - 1) (hLδ : (L : ℝ) ≤ δ * n) (r : ℝ≥0)
    (hr : (r : ℝ) ≤ 1 - β / (1 - δ) - δ * K / (1 - δ))
    (j : Fin L) (b : Fin j.val → Fin n) :
    (∑ w ∈ Finset.univ.filter (fun w => wordObservation d j.val (by omega) w = b),
      observedHeadWeight d K hL r j w) =
      r * (Finset.univ.filter (fun w => wordObservation d j.val (by omega) w = b)).card := by
  have hF : Finset.univ.filter (fun w => wordObservation d j.val (by omega) w = b) =
      prefixFinset d (List.ofFn b) := by
    ext w
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      wordObservation_eq_iff d j.val (by omega) w b
  rw [hF]
  calc
    _ = ∑ w ∈ prefixFinset d (List.ofFn b),
        Probability.thinnedHeadWeight (prefixFinset d (List.ofFn b))
          (fun x => GoodPosition d K x (initialWordIndex hL j)) r w := by
      apply Finset.sum_congr rfl
      intro w hw
      have hobs := (wordObservation_eq_iff d j.val (by omega) w b).mpr hw
      simp only [observedHeadWeight, hobs]
    _ = _ := Probability.sum_thinnedHeadWeight _ _ _
      (prefix_goodFraction_bound d hd K β δ hβ hδ hδ1 hmass hL hLδ r hr j b)

theorem observedHeadWeight_adapted (d : Fin n → ℕ) (K : ℕ) (hL : L ≤ n - 1)
    (r : ℝ≥0) (i j : Fin L) (hij : i.val < j.val) (x y : WordSpace d)
    (hxy : wordObservation d j.val (by omega) x = wordObservation d j.val (by omega) y) :
    observedHeadWeight d K hL r i x = observedHeadWeight d K hL r i y := by
  have hp := wordObservation_mono d i.val j.val (by omega) (by omega) hij.le x y hxy
  have hg := goodPosition_iff_of_observation_eq d K j.val (by omega) x y hxy
    (initialWordIndex hL i) hij
  simp only [observedHeadWeight, hp, Probability.thinnedHeadWeight, hg]

end CriticalTrees.FoataFuchs
