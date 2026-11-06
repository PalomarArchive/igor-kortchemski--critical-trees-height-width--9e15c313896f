module

public import CriticalTrees.Probability.FiniteAveraging
public import Mathlib.Algebra.BigOperators.Fin

/-! # Products with successive finite-fibre averages -/

@[expose] public section

open scoped BigOperators NNReal

namespace CriticalTrees.Probability

/-- Successive factors have the product of their conditional fibre means as
their total mean when each earlier factor is constant on every later
observation fibre. -/
theorem sum_prod_of_fiber_averages {α : Type*} [Fintype α] (L : ℕ)
    (fiberType : Fin L → Type*)
    [∀ j, Fintype (fiberType j)] [∀ j, DecidableEq (fiberType j)]
    (obs : ∀ j, α → fiberType j) (f : Fin L → α → ℝ≥0)
    (c : Fin L → ℝ≥0)
    (hbal : ∀ j b,
      (∑ x ∈ Finset.univ.filter (fun x => obs j x = b), f j x) =
        c j * ((Finset.univ.filter (fun x => obs j x = b)).card : ℝ≥0))
    (hconst : ∀ i j, i.val < j.val → ∀ x y,
      obs j x = obs j y → f i x = f i y) :
    (∑ x, ∏ j : Fin L, f j x) =
      (Fintype.card α : ℝ≥0) * ∏ j : Fin L, c j := by
  induction L with
  | zero => simp
  | succ L ih =>
      let last : Fin (L + 1) := Fin.last L
      let G : α → ℝ≥0 := fun x => ∏ j : Fin L, f j.castSucc x
      have hprefix :
          (∑ x : α, ∏ j : Fin L, f j.castSucc x) =
            (Fintype.card α : ℝ≥0) * ∏ j : Fin L, c j.castSucc := by
        apply ih (fiberType := fun j => fiberType j.castSucc)
          (obs := fun j => obs j.castSucc)
          (f := fun j => f j.castSucc) (c := fun j => c j.castSucc)
        · intro j b
          simpa using hbal j.castSucc b
        · intro i j hij x y hxy
          exact hconst i.castSucc j.castSucc hij x y hxy
      have hG : ∀ x y, obs last x = obs last y → G x = G y := by
        intro x y hxy
        dsimp [G]
        apply Finset.prod_congr rfl
        intro i _
        exact hconst i.castSucc last (by simp [last]) x y hxy
      have hstep := sum_mul_fiber_constant (obs last)
        (fun _ : α => (1 : ℝ≥0)) (f last) G (c last) hG (by
          intro b
          simpa only [one_mul, Finset.sum_const, nsmul_one] using hbal last b)
      calc
        (∑ x : α, ∏ j : Fin (L + 1), f j x) =
            ∑ x : α, G x * f last x := by
              apply Finset.sum_congr rfl
              intro x _
              simp [G, last, Fin.prod_univ_castSucc]
        _ = c last * ∑ x : α, G x := by simpa using hstep
        _ = c last * ((Fintype.card α : ℝ≥0) * ∏ j : Fin L, c j.castSucc) := by
              rw [hprefix]
        _ = (Fintype.card α : ℝ≥0) * ∏ j : Fin (L + 1), c j := by
              rw [Fin.prod_univ_castSucc]
              ring

end CriticalTrees.Probability
