module

public import CriticalTrees.Probability.IntegerSumMass

/-! # Exact transport of iid sums to integer increments -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace CriticalTrees.Probability

theorem iid_map_integer_sum_real_countable {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (x : α → ℤ) (n : ℕ) (k : ℤ) :
    (Measure.pi (fun _ : Fin n => (p.map x).toMeasure)).real {ω | ∑ i, ω i = k} =
      (Measure.pi (fun _ : Fin n => p.toMeasure)).real {ω | ∑ i, x (ω i) = k} := by
  have hx : Measurable x := measurable_of_countable _
  have heq := Measure.pi_map_pi (μ := fun _ : Fin n => p.toMeasure)
    (f := fun _ : Fin n => x) (fun _ => hx.aemeasurable)
  simp_rw [PMF.toMeasure_map x p hx] at heq
  rw [measureReal_def, ← heq, Measure.map_apply (measurable_of_countable _)
    (Set.to_countable _).measurableSet]
  rfl

theorem sum_shifted_nat_eq (n : ℕ) (ω : Fin n → ℕ) :
    (∑ i, ((ω i : ℤ) - 1)) = ((∑ i, ω i : ℕ) : ℤ) - (n : ℤ) := by
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sum]

/-- Exact probability transport, including empty products and zero offspring sums. -/
theorem iid_nat_sum_eq_shifted_integer_sum_mass (ρ : PMF ℕ) (n q : ℕ) :
    ((Measure.pi (fun _ : Fin n => ρ.toMeasure)) {ω | (∑ i, ω i) = q}).toReal =
      integerSumMass (ρ.map (fun k : ℕ => (k : ℤ) - 1)) n ((q : ℤ) - (n : ℤ)) := by
  have hsets : {ω : Fin n → ℕ | (∑ i, ((ω i : ℤ) - 1)) = (q : ℤ) - (n : ℤ)} =
      {ω | (∑ i, ω i) = q} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [sum_shifted_nat_eq]
    omega
  have h := iid_map_integer_sum_real_countable ρ (fun k : ℕ => (k : ℤ) - 1)
    n ((q : ℤ) - (n : ℤ))
  rw [hsets] at h
  simpa only [integerSumMass, measureReal_def] using h.symm

theorem iid_nat_bridge_eq_shifted_integer_sum_mass (ρ : PMF ℕ) (n : ℕ) (hn : 1 ≤ n) :
    ((Measure.pi (fun _ : Fin n => ρ.toMeasure)) {ω | (∑ i, ω i) = n - 1}).toReal =
      integerSumMass (ρ.map (fun k : ℕ => (k : ℤ) - 1)) n (-1) := by
  have hcast : ((n - 1 : ℕ) : ℤ) - (n : ℤ) = -1 := by omega
  simpa only [hcast] using iid_nat_sum_eq_shifted_integer_sum_mass ρ n (n - 1)

end CriticalTrees.Probability
