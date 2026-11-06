module

public import CriticalTrees.Cauchy.LocalBridgeConvolution
import Mathlib.Tactic

/-! # Splitting the no-large-jump event into two iid blocks -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators

namespace CriticalTrees.Cauchy

/-- Finite-product convolution form of the no-large-jump bound. -/
theorem split_no_large_probability_le (μ : PMF ℕ) (m l : ℕ) (y Qm Ql : ℝ)
    (hQm : 0 ≤ Qm) (hQl : 0 ≤ Ql)
    (hm : ∀ k : ℤ, ((Measure.pi fun _ : Fin m => μ.toMeasure)
      {ω | ∑ i, ((ω i : ℤ) - 1) = k}).toReal ≤ Qm)
    (hl : ∀ k : ℤ, ((Measure.pi fun _ : Fin l => μ.toMeasure)
      {ω | ∑ i, ((ω i : ℤ) - 1) = k}).toReal ≤ Ql) :
    ((Measure.pi fun _ : Fin (m + l) => μ.toMeasure)
      {ω | ∑ i, ((ω i : ℤ) - 1) = -1 ∧ ∀ i, (ω i : ℝ) - 1 ≤ y}).toReal ≤
      Ql * ((Measure.pi fun _ : Fin m => μ.toMeasure)
        {ω | -1 ≤ ∑ i, ((ω i : ℝ) - 1) ∧ ∀ i, (ω i : ℝ) - 1 ≤ y}).toReal +
      Qm * ((Measure.pi fun _ : Fin l => μ.toMeasure)
        {ω | -1 ≤ ∑ i, ((ω i : ℝ) - 1) ∧ ∀ i, (ω i : ℝ) - 1 ≤ y}).toReal := by
  let P (s : ℕ) := Measure.pi fun _ : Fin s => μ.toMeasure
  let f {s : ℕ} (ω : Fin s → ℕ) : ℤ := ∑ i, ((ω i : ℤ) - 1)
  let U (s : ℕ) : Set (Fin s → ℕ) := {ω | ∀ i, (ω i : ℝ) - 1 ≤ y}
  let E : Set (Fin (m + l) → ℕ) := {ω | f ω = -1 ∧ ω ∈ U (m + l)}
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin l => ℕ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + l) => ℕ) finSumFinEquiv)
  have hp := measurePreserving_join_blocks μ m l
  have heL (p : (Fin m → ℕ) × (Fin l → ℕ)) (i : Fin m) : e p (Fin.castAdd l i) = p.1 i := by
    simp only [e, MeasurableEquiv.trans_apply]
    rw [← finSumFinEquiv_apply_left, MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  have heR (p : (Fin m → ℕ) × (Fin l → ℕ)) (i : Fin l) : e p (Fin.natAdd m i) = p.2 i := by
    simp only [e, MeasurableEquiv.trans_apply]
    rw [← finSumFinEquiv_apply_right, MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  have heq : e ⁻¹' E = {p | f p.1 + f p.2 = -1 ∧ p.1 ∈ U m ∧ p.2 ∈ U l} := by
    ext p
    have hsum : f (e p) = f p.1 + f p.2 := by
      dsimp only [f]
      rw [Fin.sum_univ_add]
      simp_rw [heL, heR]
    have hall : e p ∈ U (m + l) ↔ p.1 ∈ U m ∧ p.2 ∈ U l := by
      constructor
      · intro h
        exact ⟨fun i => by simpa only [heL] using h (Fin.castAdd l i),
          fun i => by simpa only [heR] using h (Fin.natAdd m i)⟩
      · rintro ⟨hL, hR⟩ i
        obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin l ≃ Fin (m + l)).surjective i
        cases j with
        | inl j => simpa only [finSumFinEquiv_apply_left, heL] using hL j
        | inr j => simpa only [finSumFinEquiv_apply_right, heR] using hR j
    change (f (e p) = -1 ∧ e p ∈ U (m + l)) ↔ _
    rw [hsum, hall]
    rfl
  have hmeasure : P (m + l) E =
      (P m).prod (P l) {p | f p.1 + f p.2 = -1 ∧ p.1 ∈ U m ∧ p.2 ∈ U l} := by
    have hh := congrArg (fun ν : Measure (Fin (m + l) → ℕ) => ν E) hp.map_eq
    rw [Measure.map_apply hp.measurable (Set.to_countable E).measurableSet] at hh
    exact hh.symm.trans (congrArg ((P m).prod (P l)) heq)
  have hm' (k : ℤ) : P m {ω | f ω = k} ≤ ENNReal.ofReal Qm := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hm k)
  have hl' (k : ℤ) : P l {ω | f ω = k} ≤ ENNReal.ofReal Ql := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hl k)
  have h := product_bridge_bound (P m) (P l) f f (U m) (U l)
    (ENNReal.ofReal Qm) (ENNReal.ofReal Ql) hm' hl'
  rw [← hmeasure] at h
  have hreal := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hQm, ENNReal.toReal_ofReal hQl] at hreal
  have hcast {s : ℕ} (ω : Fin s → ℕ) :
      (-1 ≤ f ω) ↔ -1 ≤ ∑ i, ((ω i : ℝ) - 1) := by
    have he : (f ω : ℝ) = ∑ i, ((ω i : ℝ) - 1) := by dsimp [f]; push_cast; rfl
    rw [← he]
    exact_mod_cast (Iff.rfl : (-1 ≤ f ω) ↔ -1 ≤ f ω)
  simp only [hcast] at hreal
  simpa only [P, E, U, f, mem_ofPred_eq] using hreal

end CriticalTrees.Cauchy
