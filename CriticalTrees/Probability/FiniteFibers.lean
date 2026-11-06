module

public import CriticalTrees.Probability.UniformFiber

/-! # Recovering a discrete measure from finite fibres with constant atoms -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CriticalTrees.Probability

theorem eq_of_finite_fibers_of_constant_atoms {α β : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    (μ ν : Measure α) (q : α → β)
    (hfinite : ∀ a, {x | q x = q a}.Finite)
    (hμ : ∀ a b, q a = q b → μ {a} = μ {b})
    (hν : ∀ a b, q a = q b → ν {a} = ν {b})
    (hmass : ∀ b, μ {x | q x = b} = ν {x | q x = b}) : μ = ν := by
  classical
  apply Measure.ext_of_singleton
  intro a
  let F := (hfinite a).toFinset
  have hF : (F : Set α) = {x | q x = q a} := (hfinite a).coe_toFinset
  have ha : a ∈ F := by simp only [← Finset.mem_coe, hF, Set.mem_ofPred_eq]
  have hcard : (F.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨a, ha⟩).ne'
  have h := hmass (q a)
  rw [← hF, measure_finset_eq_card_mul μ F (μ {a})
    (fun x hx => hμ x a (by simpa only [← Finset.mem_coe, hF, Set.mem_ofPred_eq] using hx)),
    measure_finset_eq_card_mul ν F (ν {a})
    (fun x hx => hν x a (by simpa only [← Finset.mem_coe, hF, Set.mem_ofPred_eq] using hx))] at h
  exact (ENNReal.mul_right_inj hcard (by simp)).mp h

end CriticalTrees.Probability
