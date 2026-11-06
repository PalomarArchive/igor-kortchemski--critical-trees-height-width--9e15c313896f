module

public import CriticalTrees.Universal.BridgeMaximum
public import CriticalTrees.Law.Exploration
public import CriticalTrees.Law.SizeSupport
public import CriticalTrees.Walk.Bounds

/-!
# Critical conditioned trees have sublinear width

The actual FIFO queue bound has an additive one. This is absorbed at large
sizes using strict slack; the Vervaat maximum is bounded by the bridge range,
without using the false exact equality printed in the source.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace CriticalTrees.Universal

/-- Some actual BFS prefix witnesses the corrected queue upper bound for width. -/
theorem exists_breadthFirst_prefix_width_bound (t : PlaneTree) :
    ∃ i : ℕ, i < t.size ∧ (t.width : ℝ) ≤
      ((((PlaneForest.breadthFirstIncrements [t]).take i).sum : ℤ) : ℝ) + 1 := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range t.size)
    ⟨0, Finset.mem_range.mpr t.size_pos⟩
    (fun i => (t.breadthFirstWalk i).toNat)
  have hilt : i < t.size := Finset.mem_range.mp hi
  have hwidth := t.width_le_maxBreadthFirstWalk_add_one
  change t.width ≤ (Finset.range t.size).sup (fun j => (t.breadthFirstWalk j).toNat) + 1
    at hwidth
  rw [hmax] at hwidth
  have hreal : (t.width : ℝ) ≤ ((t.breadthFirstWalk i).toNat : ℝ) + 1 := by
    exact_mod_cast hwidth
  have hcast : ((t.breadthFirstWalk i).toNat : ℝ) = (t.breadthFirstWalk i : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (PlaneTree.breadthFirstWalk_nonneg hilt)
  rw [hcast, PlaneTree.breadthFirstWalk_eq_sum t i (Nat.le_of_lt hilt)] at hreal
  exact ⟨i, hilt, hreal⟩

/-- A strict upper-prefix event for an increment word, including its endpoints. -/
def prefixAboveEvent (n : ℕ) (B : ℝ) : Set (List ℤ) :=
  {xs | ∃ m : ℕ, m ≤ n ∧ B < (((xs.take m).sum : ℤ) : ℝ)}

/-- A large transformed prefix requires a large absolute original prefix. -/
theorem vervaat_above_subset_bridge_maximum (n : ℕ) (ε : ℝ) :
    vervaatEvent n (prefixAboveEvent n ((ε / 2) * n)) ⊆
      bridgeMaximumEvent n (ε / 4) := by
  rintro ω ⟨hx, m, hm, hgt⟩
  by_contra hbad
  have hbound : ∀ j ≤ n,
      |((((stepWord ω).take j).sum : ℤ) : ℝ)| ≤ (ε / 4) * n := by
    intro j hj
    have hnot : ¬ (ε / 4) * n ≤ |((((stepWord ω).take j).sum : ℤ) : ℝ)| :=
      fun h => hbad ⟨j, hj, h⟩
    exact (lt_of_not_ge hnot).le
  have h := sum_take_vervaatWord_real_le_two_mul ⟨stepWord ω, hx⟩ hm hbound
  change (ε / 2) * n <
    (((vervaatWord ⟨stepWord ω, hx⟩).take m).sum : ℝ) at hgt
  linarith

/-- The corrected queue estimate and actual Vervaat law transfer a linear width
event to the conditioned bridge maximum event. -/
theorem width_event_le_bridge_maximum (μ : PMF ℕ) (n : ℕ) {ε : ℝ}
    (hslack : 1 < (ε / 2) * (n : ℝ)) :
    (Law.sizeLaw μ n {t : PlaneTree | ε * n ≤ (t.width : ℝ)}).toReal ≤
      ((Measure.pi fun _ : Fin n => μ.toMeasure)[|countBridges n]
        (bridgeMaximumEvent n (ε / 4))).toReal := by
  let A := prefixAboveEvent n ((ε / 2) * n)
  have htree := Law.sizeLaw_mono_on_size μ n
    {t : PlaneTree | ε * n ≤ (t.width : ℝ)}
    {t | PlaneForest.breadthFirstIncrements [t] ∈ A} (by
      intro t ht hwidth
      obtain ⟨i, hi, hprefix⟩ := exists_breadthFirst_prefix_width_bound t
      refine ⟨i, by omega, ?_⟩
      change ε * n ≤ (t.width : ℝ) at hwidth
      linarith)
  rw [Law.sizeLaw_bfs_vervaat μ n A] at htree
  have hmono := measure_mono (vervaat_above_subset_bridge_maximum n ε)
    (μ := (Measure.pi fun _ : Fin n => μ.toMeasure)[|countBridges n])
  exact ENNReal.toReal_mono (measure_ne_top _ _) (htree.trans hmono)

/-- Quantitative form of source `cor:width_bound`, valid canonically at every
size. For every fixed positive linear threshold its probability is exponentially
small; no second moment is required. -/
theorem exists_exp_width_bound (μ : PMF ℕ) (hc : Law.IsCritical μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Law.sizeLaw μ n {t : PlaneTree | ε * n ≤ (t.width : ℝ)}).toReal ≤
        Real.exp (-δ * n) := by
  obtain ⟨δ, hδ, N₀, hN₀⟩ := exists_exp_cond_bridge_maximum μ hc
    (show 0 < ε / 4 by positivity)
  have hlinear : Tendsto (fun n : ℕ => (ε / 2) * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (half_pos hε) (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N₁, hN₁⟩ := (hlinear.eventually (eventually_gt_atTop 1)).exists_forall_of_atTop
  refine ⟨δ, hδ, max N₀ N₁, ?_⟩
  intro n hn
  exact (width_event_le_bridge_maximum μ n (hN₁ n ((le_max_right _ _).trans hn))).trans
    (hN₀ n ((le_max_left _ _).trans hn))

/-- Source `cor:width_bound` and the width half of `thm:height_critical0`:
width divided by size tends to zero in probability along admissible sizes. -/
theorem tendsto_width_probability_zero (μ : PMF ℕ) (hc : Law.IsCritical μ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      (Law.sizeLaw μ n {t : PlaneTree | ε * n ≤ (t.width : ℝ)}).toReal)
      (Law.admissibleAtTop μ) (𝓝 0) := by
  obtain ⟨δ, hδ, N, hN⟩ := exists_exp_width_bound μ hc hε
  have hlinear : Tendsto (fun n : ℕ => δ * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hδ (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim : Tendsto (fun n : ℕ => Real.exp (-δ * (n : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlinear)
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _
    (hlim.mono_left (show Law.admissibleAtTop μ ≤ atTop from inf_le_left))
  exact ((eventually_ge_atTop N).mono fun n hn => hN n hn).filter_mono inf_le_left

/-- The maximum offspring degree is also sublinear in probability, as asserted
after source `lem:nomasshighdegrees`. Here it follows from the proved width
bound and the deterministic degree-to-generation injection. -/
theorem tendsto_maxDegree_probability_zero (μ : PMF ℕ) (hc : Law.IsCritical μ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      (Law.sizeLaw μ n {t : PlaneTree | ε * n ≤ (t.maxDegree : ℝ)}).toReal)
      (Law.admissibleAtTop μ) (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    (Eventually.of_forall fun n => ?_) (tendsto_width_probability_zero μ hc hε)
  apply ENNReal.toReal_mono (Law.sizeLaw_apply_ne_top μ n _)
  apply measure_mono
  intro t ht
  have hdeg : (t.maxDegree : ℝ) ≤ (t.width : ℝ) := by
    exact_mod_cast t.maxDegree_le_width
  exact ht.trans hdeg

end CriticalTrees.Universal
