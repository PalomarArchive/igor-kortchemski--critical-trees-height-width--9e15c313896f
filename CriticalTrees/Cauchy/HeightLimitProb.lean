module

public import CriticalTrees.Cauchy.HeightLimitDet
public import CriticalTrees.Cauchy.ProgenyBound
public import CriticalTrees.Cauchy.WeakRecords

/-! # Hub depth: expected reversed weak-record count and Markov (blueprint Lemma 12) -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalTrees.Cauchy

/-- Full time reversal of the coordinates. -/
theorem stepSum_comp_rev {m : ℕ} (ω : Fin m → ℕ) {i : ℕ} (hi : i ≤ m) :
    stepSum m i (fun l => ω (revJ m m le_rfl l)) = stepSum m m ω - stepSum m (m - i) ω := by
  rw [stepSum_eq_range hi, stepSum_eq_range le_rfl, stepSum_eq_range (by omega),
    ← rev_sum (stepExt ω) m i hi]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hli : l < i := Finset.mem_range.1 hl
  have hlm : l < m := by omega
  have hj1 : m - 1 - l < m := by omega
  simp [stepExt, hlm, hj1, revJ]

theorem stepSum_eq_take {m : ℕ} (ω : Fin m → ℕ) {k : ℕ} (hk : k ≤ m) :
    stepSum m k ω = ((stepWord ω).take k).sum := by
  rw [take_stepWord_sum ω k hk]
  rfl

/-- The reversed-record count of the step word is the forward record count of the reversed
vector. -/
theorem card_reversedWeakRecordIndices_stepWord {m : ℕ} (ω : Fin m → ℕ) :
    (reversedWeakRecordIndices (stepWord ω)).card =
      ((Finset.Icc 1 m).filter (fun j =>
        ∀ i ≤ j, (∑ l : Fin m, if (l : ℕ) < i then
            ((ω (revJ m m le_rfl l) : ℤ) - 1) else 0) ≤
          (∑ l : Fin m, if (l : ℕ) < j then
            ((ω (revJ m m le_rfl l) : ℤ) - 1) else 0))).card := by
  have hlen : (stepWord ω).length = m := by simp [stepWord]
  congr 1
  unfold reversedWeakRecordIndices
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, hlen]
  refine and_congr_right fun hj => ?_
  have hjm : j ≤ m := hj.2
  have key : ∀ i ≤ j, (∑ l : Fin m, if (l : ℕ) < i then
            ((ω (revJ m m le_rfl l) : ℤ) - 1) else 0) =
      (stepWord ω).sum - ((stepWord ω).take (m - i)).sum := by
    intro i hi
    have := stepSum_comp_rev ω (i := i) (by omega)
    rw [stepSum_eq_take ω (k := m - i) (by omega), stepSum_eq_take ω (k := m) le_rfl] at this
    simpa [stepSum, List.take_of_length_le (le_of_eq hlen)] using this
  constructor
  · intro h i hi
    rw [key i hi, key j le_rfl]
    exact h i hi
  · intro h i hi
    have := h i hi
    rwa [key i hi, key j le_rfl] at this

theorem integral_card_reversedWeakRecordIndices (μ : PMF ℕ) (hm : Law.IsCritical μ) (m : ℕ) :
    (∫ ω, ((reversedWeakRecordIndices (stepWord ω)).card : ℝ)
        ∂(Measure.pi fun _ : Fin m => μ.toMeasure)) =
      ∑ j ∈ Finset.Icc 1 m, (1 - ∑ k ∈ Finset.range (j + 1), (Law.sizeMass μ k).toReal) := by
  set P := Measure.pi fun _ : Fin m => μ.toMeasure with hP
  set F : (Fin m → ℕ) → ℝ := fun ω => (((Finset.Icc 1 m).filter (fun j =>
        ∀ i ≤ j, (∑ l : Fin m, if (l : ℕ) < i then ((ω l : ℤ) - 1) else 0) ≤
          (∑ l : Fin m, if (l : ℕ) < j then ((ω l : ℤ) - 1) else 0))).card : ℝ) with hFdef
  have hF : ∀ ω : Fin m → ℕ, ((reversedWeakRecordIndices (stepWord ω)).card : ℝ) =
      F (fun l => ω (revJ m m le_rfl l)) := by
    intro ω
    rw [card_reversedWeakRecordIndices_stepWord]
  simp_rw [hF]
  let σ : Equiv.Perm (Fin m) := (revJ_involutive m m le_rfl).toPerm
  have hf := MeasureTheory.measurePreserving_piCongrLeft (α := fun _ : Fin m => ℕ)
    (fun _ : Fin m => μ.toMeasure) σ
  have he : ∀ ω : Fin m → ℕ, (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℕ) σ) ω =
      fun l => ω (revJ m m le_rfl l) := by
    intro ω
    funext l
    obtain ⟨a, rfl⟩ := σ.surjective l
    have h1 := Equiv.piCongrLeft_apply_apply (P := fun _ : Fin m => ℕ) σ ω a
    rw [MeasurableEquiv.coe_piCongrLeft, h1]
    simp [σ, (revJ_involutive m m le_rfl) a]
  have hint := hf.integral_comp' (g := F)
  simp_rw [he] at hint
  rw [hint]
  exact expected_weak_records μ hm m

/-- Markov's inequality for the reversed weak-record count. -/
theorem prob_reversedWeakRecords_ge (μ : PMF ℕ) (hm : Law.IsCritical μ) (m : ℕ) {t : ℝ}
    (ht : 0 < t) :
    ((Measure.pi fun _ : Fin m => μ.toMeasure)
        {ω | t ≤ ((reversedWeakRecordIndices (stepWord ω)).card : ℝ)}).toReal ≤
      (∑ j ∈ Finset.Icc 1 m, (1 - ∑ k ∈ Finset.range (j + 1), (Law.sizeMass μ k).toReal)) / t := by
  set P := Measure.pi fun _ : Fin m => μ.toMeasure with hP
  set f : (Fin m → ℕ) → ℝ := fun ω => ((reversedWeakRecordIndices (stepWord ω)).card : ℝ)
  have hmeas : Measurable f := measurable_of_countable f
  have hint : Integrable f P := by
    refine Integrable.of_bound (C := (m : ℝ)) hmeas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    have : (reversedWeakRecordIndices (stepWord ω)).card ≤ m := by
      have hlen : (stepWord ω).length = m := by simp [stepWord]
      unfold reversedWeakRecordIndices
      calc _ ≤ (Finset.Icc 1 (stepWord ω).length).card := Finset.card_filter_le _ _
        _ ≤ m := by simp [hlen]
    change ((reversedWeakRecordIndices (stepWord ω)).card : ℝ) ≤ m
    exact_mod_cast this
  have h := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := f)
    (Filter.Eventually.of_forall fun ω => Nat.cast_nonneg _) hint t
  rw [integral_card_reversedWeakRecordIndices μ hm m] at h
  rw [le_div_iff₀ ht, mul_comm]
  exact h

end CriticalTrees.Cauchy
