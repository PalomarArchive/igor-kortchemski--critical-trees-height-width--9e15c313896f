module

public import CriticalTrees.Walk.ConditionalPrefix
public import CriticalTrees.Law.Conditioned
public import CriticalTrees.Tree.Excursion
public import CriticalTrees.Law.ProgenyGF
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # First-hit masses of the actual iid walk equal the size masses -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CriticalTrees.Cauchy

noncomputable section

theorem hitEvent_eq_iUnion_treeCylinder (n : ℕ) :
    Walk.hitEvent n = ⋃ t : {t : PlaneTree // t.size = n}, Walk.treeCylinder t.1 := by
  ext ω
  constructor
  · intro h
    obtain ⟨t, ht, _⟩ := (PlaneTree.isTreeExcursion_iff_existsUnique _).1 h
    have hsize : t.size = n := by
      rw [← PlaneTree.length_increments, ht]; exact Walk.length_prefixSteps n ω
    refine Set.mem_iUnion.2 ⟨⟨t, hsize⟩, ?_⟩
    change Walk.prefixSteps t.size ω = t.increments
    rw [hsize]; exact ht.symm
  · intro h
    obtain ⟨⟨t, hs⟩, hω⟩ := Set.mem_iUnion.1 h
    have := Walk.mem_hitEvent_of_mem_treeCylinder hω
    rwa [hs] at this

theorem sequenceLaw_hitEvent (μ : PMF ℕ) (n : ℕ) :
    Walk.sequenceLaw μ (Walk.hitEvent n) = Law.sizeMass μ n := by
  rw [hitEvent_eq_iUnion_treeCylinder, measure_iUnion
    (fun (s t : {t : PlaneTree // t.size = n}) hst =>
      Walk.pairwise_disjoint_treeCylinder (fun h => hst (Subtype.ext h)))
    (fun t : {t : PlaneTree // t.size = n} => Walk.measurableSet_treeCylinder t.1)]
  simp_rw [Walk.treeCylinder_mass]
  rw [Law.sizeMass]
  exact (tsum_subtype ({t : PlaneTree | t.size = n}) (fun t => t.weight μ)).trans (by
    refine tsum_congr fun t => ?_
    simp [Set.indicator, Law.treeMass])

theorem not_nonneg_iff_mem_iUnion (j : ℕ) (ω : Walk.SampleSpace) :
    (¬ ∀ i ≤ j, 0 ≤ Walk.partialSum i ω) ↔
      ω ∈ ⋃ k ∈ Finset.range (j + 1), Walk.hitEvent k := by
  classical
  constructor
  · intro h
    push Not at h
    obtain ⟨i, hij, hi⟩ := h
    have hex : ∃ i, Walk.partialSum i ω < 0 := ⟨i, hi⟩
    have hk := Nat.find_spec hex
    have hkle : Nat.find hex ≤ j := (Nat.find_min' hex hi).trans hij
    have hmin : ∀ m < Nat.find hex, 0 ≤ Walk.partialSum m ω := fun m hm =>
      not_lt.1 (Nat.find_min hex hm)
    obtain ⟨k', hk'⟩ : ∃ k', Nat.find hex = k' + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
      rw [h0] at hk
      simp at hk
    have hstep := Walk.partialSum_succ k' ω
    have hprev := hmin k' (by omega)
    have hcount : (0 : ℤ) ≤ (ω k' : ℤ) := by positivity
    rw [hk'] at hk
    refine Set.mem_iUnion₂.2 ⟨Nat.find hex, Finset.mem_range.2 (by omega), ?_⟩
    rw [Walk.hitEvent_iff_firstMinusOne]
    refine ⟨by rw [hk']; omega, fun m hm => ?_⟩
    have := hmin m hm
    omega
  · intro h
    obtain ⟨k, hk, hω⟩ := Set.mem_iUnion₂.1 h
    rw [Walk.hitEvent_iff_firstMinusOne] at hω
    intro hall
    have := hall k (by have := Finset.mem_range.1 hk; omega)
    omega

theorem sequenceLaw_nonneg (μ : PMF ℕ) (j : ℕ) :
    Walk.sequenceLaw μ {ω | ∀ i ≤ j, 0 ≤ Walk.partialSum i ω} =
      1 - ∑ k ∈ Finset.range (j + 1), Law.sizeMass μ k := by
  have hcompl : {ω | ∀ i ≤ j, 0 ≤ Walk.partialSum i ω}ᶜ =
      ⋃ k ∈ Finset.range (j + 1), Walk.hitEvent k := by
    ext ω
    exact not_nonneg_iff_mem_iUnion j ω
  have hmeas : MeasurableSet (⋃ k ∈ Finset.range (j + 1), Walk.hitEvent k) :=
    Finset.measurableSet_biUnion _ fun k _ => Walk.measurableSet_hitEvent k
  have hs : MeasurableSet {ω | ∀ i ≤ j, 0 ≤ Walk.partialSum i ω} := by
    rw [← compl_compl {ω | ∀ i ≤ j, 0 ≤ Walk.partialSum i ω}, hcompl]
    exact hmeas.compl
  have hU : Walk.sequenceLaw μ (⋃ k ∈ Finset.range (j + 1), Walk.hitEvent k) =
      ∑ k ∈ Finset.range (j + 1), Law.sizeMass μ k := by
    rw [measure_biUnion_finset _ fun k _ => Walk.measurableSet_hitEvent k]
    · exact Finset.sum_congr rfl fun k _ => sequenceLaw_hitEvent μ k
    · intro a _ b _ hab
      refine Set.disjoint_left.2 fun ω ha hb => hab (Walk.hitEvent_unique ha hb)
  have h1 := prob_compl_eq_one_sub (μ := Walk.sequenceLaw μ) hs
  rw [hcompl, hU] at h1
  rw [h1, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

/-- The partial sum of the first `i` increments of a vector of `m` offspring counts. -/
def stepSum (m i : ℕ) (ω : Fin m → ℕ) : ℤ :=
  ∑ l : Fin m, if (l : ℕ) < i then ((ω l : ℤ) - 1) else 0

/-- Increment sequence extended by zero. -/
def stepExt {m : ℕ} (ω : Fin m → ℕ) (l : ℕ) : ℤ :=
  if h : l < m then (ω ⟨l, h⟩ : ℤ) - 1 else 0

theorem stepSum_eq_range {m i : ℕ} (hi : i ≤ m) (ω : Fin m → ℕ) :
    stepSum m i ω = ∑ l ∈ Finset.range i, stepExt ω l := by
  have h1 : stepSum m i ω = ∑ l : Fin m, (if (l : ℕ) < i then stepExt ω l else 0) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [stepExt, l.isLt]
  rw [h1, Fin.sum_univ_eq_sum_range (fun l => if l < i then stepExt ω l else 0) m,
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext l
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem partialSum_eq_range (ω : Walk.SampleSpace) (i : ℕ) :
    Walk.partialSum i ω = ∑ l ∈ Finset.range i, ((ω l : ℤ) - 1) := by
  unfold Walk.partialSum Walk.prefixSteps stepWord Walk.prefixCounts
  rw [List.sum_ofFn]
  exact Fin.sum_univ_eq_sum_range (fun l => (ω l : ℤ) - 1) i

theorem stepSum_prefixCounts {m i : ℕ} (hi : i ≤ m) (ω : Walk.SampleSpace) :
    stepSum m i (Walk.prefixCounts m ω) = Walk.partialSum i ω := by
  rw [stepSum_eq_range hi, partialSum_eq_range]
  refine Finset.sum_congr rfl fun l hl => ?_
  have : l < m := lt_of_lt_of_le (Finset.mem_range.1 hl) hi
  simp [stepExt, this, Walk.prefixCounts]

theorem rev_sum (g : ℕ → ℤ) (j : ℕ) :
    ∀ i ≤ j, ∑ l ∈ Finset.range i, g (j - 1 - l) =
      ∑ l ∈ Finset.range j, g l - ∑ l ∈ Finset.range (j - i), g l := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    rw [Finset.sum_range_succ, ih (by omega)]
    have : j - i = (j - (i + 1)) + 1 := by omega
    rw [this, Finset.sum_range_succ]
    have h2 : j - (i + 1) = j - 1 - i := by omega
    rw [h2]
    ring

/-- Reversal of the first `j` coordinates. -/
def revJ (m j : ℕ) (hj : j ≤ m) (l : Fin m) : Fin m :=
  if h : (l : ℕ) < j then ⟨j - 1 - l, by omega⟩ else l

theorem revJ_involutive (m j : ℕ) (hj : j ≤ m) : Function.Involutive (revJ m j hj) := by
  intro l
  unfold revJ
  by_cases h : (l : ℕ) < j
  · simp only [h, dite_true]
    have : j - 1 - (l : ℕ) < j := by omega
    simp only [this, dite_true]
    ext; simp; omega
  · simp [h]

theorem rev_iff {m j : ℕ} (hj : j ≤ m) (ω : Fin m → ℕ) :
    (∀ i ≤ j, stepSum m i ω ≤ stepSum m j ω) ↔
      (∀ i ≤ j, 0 ≤ stepSum m i (fun l => ω (revJ m j hj l))) := by
  have key : ∀ i ≤ j, stepSum m i (fun l => ω (revJ m j hj l)) =
      stepSum m j ω - stepSum m (j - i) ω := by
    intro i hi
    rw [stepSum_eq_range (by omega), stepSum_eq_range hj, stepSum_eq_range (by omega),
      ← rev_sum (stepExt ω) j i hi]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hli : l < i := Finset.mem_range.1 hl
    have hlj : l < j := by omega
    have hlm : l < m := by omega
    have hj1 : j - 1 - l < m := by omega
    simp [stepExt, hlm, hj1, revJ, hlj]
  constructor
  · intro h i hi
    rw [key i hi]
    have := h (j - i) (by omega)
    omega
  · intro h i hi
    have := h (j - i) (by omega)
    rw [key (j - i) (by omega), show j - (j - i) = i by omega] at this
    omega

theorem pi_rev (μ : PMF ℕ) {m j : ℕ} (hj : j ≤ m) (B : Set (Fin m → ℕ)) :
    Measure.pi (fun _ : Fin m => μ.toMeasure) {ω | (fun l => ω (revJ m j hj l)) ∈ B} =
      Measure.pi (fun _ : Fin m => μ.toMeasure) B := by
  let σ : Equiv.Perm (Fin m) := (revJ_involutive m j hj).toPerm
  have hf := MeasureTheory.measurePreserving_piCongrLeft (α := fun _ : Fin m => ℕ)
    (fun _ : Fin m => μ.toMeasure) σ
  have hB : MeasurableSet B := (Set.to_countable B).measurableSet
  have := hf.measure_preimage hB.nullMeasurableSet
  have hset : {ω : Fin m → ℕ | (fun l => ω (revJ m j hj l)) ∈ B} =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℕ) σ) ⁻¹' B := by
    ext ω
    have : (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℕ) σ) ω = fun l => ω (revJ m j hj l) := by
      funext l
      obtain ⟨a, rfl⟩ := σ.surjective l
      have h1 := Equiv.piCongrLeft_apply_apply (P := fun _ : Fin m => ℕ) σ ω a
      rw [MeasurableEquiv.coe_piCongrLeft, h1]
      simp [σ, (revJ_involutive m j hj) a]
    simp [this]
  rw [hset]
  exact this

/-- Probability that the walk of the first `j` steps stays nonnegative. -/
theorem pi_nonneg (μ : PMF ℕ) {m j : ℕ} (hj : j ≤ m) :
    Measure.pi (fun _ : Fin m => μ.toMeasure) {ω | ∀ i ≤ j, 0 ≤ stepSum m i ω} =
      1 - ∑ k ∈ Finset.range (j + 1), Law.sizeMass μ k := by
  rw [← Walk.prefixCounts_preimage_mass, ← sequenceLaw_nonneg]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [stepSum_prefixCounts (by omega)]

theorem pi_weak_record (μ : PMF ℕ) {m j : ℕ} (hj : j ≤ m) :
    Measure.pi (fun _ : Fin m => μ.toMeasure)
        {ω | ∀ i ≤ j, stepSum m i ω ≤ stepSum m j ω} =
      1 - ∑ k ∈ Finset.range (j + 1), Law.sizeMass μ k := by
  rw [← pi_nonneg μ hj, ← pi_rev μ hj {ω | ∀ i ≤ j, 0 ≤ stepSum m i ω}]
  congr 1
  ext ω
  exact rev_iff hj ω

theorem integral_weak_record (μ : PMF ℕ) {m j : ℕ} (hj : j ≤ m) :
    Measure.real (Measure.pi (fun _ : Fin m => μ.toMeasure))
        {ω | ∀ i ≤ j, stepSum m i ω ≤ stepSum m j ω} =
      1 - ∑ k ∈ Finset.range (j + 1), (Law.sizeMass μ k).toReal := by
  rw [Measure.real, pi_weak_record μ hj]
  have hle : ∑ k ∈ Finset.range (j + 1), Law.sizeMass μ k ≤ 1 :=
    (ENNReal.sum_le_tsum _).trans (Law.tsum_sizeMass_le_one μ)
  rw [ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_sum fun k _ => Law.sizeMass_ne_top μ k]

end
end CriticalTrees.Cauchy
