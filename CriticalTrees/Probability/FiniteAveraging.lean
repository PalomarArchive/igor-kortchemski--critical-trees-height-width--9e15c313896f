module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.NNReal.Basic

public import Mathlib.Tactic.Ring

/-! # Averaging identities on finite observation fibres -/

@[expose] public section

open scoped BigOperators NNReal

namespace CriticalTrees.Probability

/-- If a multiplicative observable is constant on each fibre of `obs`, then a
balanced weighted average on every fibre remains balanced after weighting by
that observable. -/
theorem sum_mul_fiber_constant {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (obs : α → β) (μ θ G : α → ℝ≥0) (r : ℝ≥0)
    (hG : ∀ x y, obs x = obs y → G x = G y)
    (hbal : ∀ b, (∑ x ∈ Finset.univ.filter (fun x => obs x = b), μ x * θ x) =
      r * ∑ x ∈ Finset.univ.filter (fun x => obs x = b), μ x) :
    (∑ x, μ x * G x * θ x) = r * ∑ x, μ x * G x := by
  classical
  let fiber : β → Finset α := fun b => Finset.univ.filter (fun x => obs x = b)
  have hsplit (f : α → ℝ≥0) :
      (∑ x : α, f x) = ∑ b : β, ∑ x ∈ fiber b, f x := by
    simpa [fiber] using (Finset.sum_fiberwise Finset.univ obs f).symm
  calc
    (∑ x, μ x * G x * θ x) =
        ∑ b : β, ∑ x ∈ fiber b, μ x * G x * θ x := hsplit _
    _ = ∑ b : β, r * ∑ x ∈ fiber b, μ x * G x := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hnonempty : (fiber b).Nonempty
      · obtain ⟨a, ha⟩ := hnonempty
        have hGfiber : ∀ x ∈ fiber b, G x = G a := by
          intro x hx
          apply hG x a
          exact (Finset.mem_filter.mp hx).2.trans
            (Finset.mem_filter.mp ha).2.symm
        calc
          (∑ x ∈ fiber b, μ x * G x * θ x) =
              ∑ x ∈ fiber b, G a * (μ x * θ x) := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [hGfiber x hx]
            ring
          _ = G a * ∑ x ∈ fiber b, μ x * θ x := by rw [← Finset.mul_sum]
          _ = G a * (r * ∑ x ∈ fiber b, μ x) := by rw [hbal b]
          _ = r * ∑ x ∈ fiber b, μ x * G a := by
            calc
              G a * (r * ∑ x ∈ fiber b, μ x) =
                  r * ((∑ x ∈ fiber b, μ x) * G a) := by ring
              _ = r * ∑ x ∈ fiber b, μ x * G a := by rw [Finset.sum_mul]
          _ = r * ∑ x ∈ fiber b, μ x * G x := by
            congr 1
            apply Finset.sum_congr rfl
            intro x hx
            rw [hGfiber x hx]
      · have hempty : fiber b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnonempty
        simp [hempty]
    _ = r * (∑ b : β, ∑ x ∈ fiber b, μ x * G x) := by
      rw [← Finset.mul_sum]
    _ = r * ∑ x, μ x * G x := by rw [hsplit]

end CriticalTrees.Probability
