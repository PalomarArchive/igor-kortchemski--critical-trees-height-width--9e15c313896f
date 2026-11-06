module

public import CriticalTrees.Law.MaxDegree
public import CriticalTrees.Probability.PMFRestrictionProduct
public import CriticalTrees.Probability.RestrictedRatio
public import CriticalTrees.Probability.UniqueException

/-! # The corrected maximal-degree ratio bound

Source `lem:large_degree_is_large` omits positivity of its real denominator.
We retain a division-free bound and derive the literal quotient where defined.
The exceptional increment N is offspring N+1; the residual offspring sum is
n-N-2 over n-1 coordinates.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace CriticalTrees.Optimality

/-- Division-free corrected version of source `lem:large_degree_is_large`. -/
theorem maxDegree_restricted_ratio (μ : PMF ℕ) (n N : ℕ) (_hn : Law.Admissible μ n)
    (hsize : N+1 < n) (hμ : ∃ k ∈ {k : ℕ | k ≤ N}, k ∈ μ.support) :
    let ρ := μ.filter {k : ℕ | k ≤ N} hμ
    Law.sizeLaw μ n {t : PlaneTree | t.maxDegree ≤ N} *
      (n : ℝ≥0∞) * μ (N+1) *
      (Measure.pi (fun _ : Fin (n-1) => ρ.toMeasure)) {ω | (∑ i, ω i) = n-N-2} ≤
      (Measure.pi (fun _ : Fin n => ρ.toMeasure)) {ω | (∑ i, ω i) = n-1} := by
  classical
  let ρ := μ.filter {k : ℕ | k ≤ N} hμ
  let a := μ.toMeasure {k : ℕ | k ≤ N}
  let A := Law.sizeLaw μ n {t : PlaneTree | t.maxDegree ≤ N}
  let Z := (Measure.pi (fun _ : Fin n => μ.toMeasure)) (countBridges n)
  let P := (Measure.pi (fun _ : Fin n => ρ.toMeasure)) {ω | (∑ i, ω i) = n-1}
  let Q := (Measure.pi (fun _ : Fin (n-1) => ρ.toMeasure)) {ω | (∑ i, ω i) = n-N-2}
  let c := (n:ℝ≥0∞)*μ (N+1)*Q
  have hn1 : n-1+1 = n := by omega
  have hsum : N+1+(n-N-2) = n-1 := by omega
  have hbridge : countBridges n = {ω : Fin n → ℕ | (∑ i, ω i) = n-1} := by
    ext ω
    change (∑ i, ω i)+1 = n ↔ (∑ i, ω i) = n-1
    omega
  have hmass : A*Z = a^n*P := by
    dsimp [A, Z]
    rw [Law.sizeLaw_maxDegree_le,
      ProbabilityTheory.cond_mul_eq_inter (countBridges n).to_countable.measurableSet,
      hbridge]
    exact Probability.iid_restricted_event_eq μ {k : ℕ | k ≤ N} hμ n _
  have hrest : (Measure.pi (fun _ : Fin (n-1) => μ.toMeasure))
      {ω | (∀ i, ω i ≤ N) ∧ (∑ i, ω i) = n-N-2} = a^(n-1)*Q := by
    have hsets : {ω : Fin (n-1) → ℕ | (∀ i, ω i ≤ N) ∧ (∑ i, ω i) = n-N-2} =
        {ω | (∑ i, ω i) = n-N-2} ∩ {ω | ∀ i, ω i ∈ {k : ℕ | k ≤ N}} := by
      ext ω
      exact and_comm
    rw [hsets]
    exact Probability.iid_restricted_event_eq μ {k : ℕ | k ≤ N} hμ (n-1) _
  have hdom : a^(n-1)*c ≤ Z := by
    have hu := Probability.iid_unique_exception_bound μ (n-1) (N+1) (n-N-2)
      {k : ℕ | k ≤ N} (by simp)
    rw [hn1, hsum, ← hbridge] at hu
    simp only [Set.mem_ofPred_eq] at hu
    rw [hrest] at hu
    change (n:ℝ≥0∞)*μ (N+1)*(a^(n-1)*Q) ≤ Z at hu
    calc
      a^(n-1)*c = (n:ℝ≥0∞)*μ (N+1)*(a^(n-1)*Q) := by dsimp [c]; ac_rfl
      _ ≤ Z := hu
  have hr := Probability.restricted_ratio_bound (n-1)
    (Probability.pmf_restriction_mass_ne_zero μ _ hμ) (measure_ne_top _ _)
    (show a ≤ 1 from prob_le_one) (by simpa only [hn1] using hmass) hdom
  change A*(n:ℝ≥0∞)*μ (N+1)*Q ≤ P
  calc
    A*(n:ℝ≥0∞)*μ (N+1)*Q = A*c := by dsimp [c]; ac_rfl
    _ ≤ P := hr

/-- The source's real quotient, with its necessary positive denominator guards. -/
theorem maxDegree_restricted_ratio_real (μ : PMF ℕ) (n N : ℕ) (hn : Law.Admissible μ n)
    (hsize : N+1 < n) (hμ : ∃ k ∈ {k : ℕ | k ≤ N}, k ∈ μ.support) :
    let ρ := μ.filter {k : ℕ | k ≤ N} hμ
    0 < μ (N+1) →
    0 < (Measure.pi (fun _ : Fin (n-1) => ρ.toMeasure)) {ω | (∑ i, ω i) = n-N-2} →
    (Law.sizeLaw μ n {t : PlaneTree | t.maxDegree ≤ N}).toReal ≤
      ((Measure.pi (fun _ : Fin n => ρ.toMeasure)) {ω | (∑ i, ω i) = n-1}).toReal /
        ((n : ℝ) * (μ (N+1)).toReal *
          ((Measure.pi (fun _ : Fin (n-1) => ρ.toMeasure))
            {ω | (∑ i, ω i) = n-N-2}).toReal) := by
  intro ρ hp hq
  have h := maxDegree_restricted_ratio μ n N hn hsize hμ
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
  have hnpos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hppos : 0 < (μ (N+1)).toReal := ENNReal.toReal_pos hp.ne' (μ.apply_ne_top _)
  have hqpos : 0 < ((Measure.pi (fun _ : Fin (n-1) => ρ.toMeasure))
      {ω | (∑ i, ω i) = n-N-2}).toReal := ENNReal.toReal_pos hq.ne' (measure_ne_top _ _)
  apply (le_div_iff₀ (mul_pos (mul_pos hnpos hppos) hqpos)).mpr
  simpa only [mul_assoc] using hreal

end CriticalTrees.Optimality
