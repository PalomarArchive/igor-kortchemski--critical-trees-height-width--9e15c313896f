module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring

/-! # Linear growth from uniformly bounded unit shifts -/

@[expose] public section

namespace CriticalTrees.Probability

/-- Repeated unit steps give the integer part of the growth estimate. -/
theorem abs_sub_le_nat_mul_of_uniform_shift {h : ℝ → ℝ} {ε T : ℝ}
    (hlocal : ∀ t : ℝ, T ≤ t → ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |h (t + v) - h t| ≤ ε) {x : ℝ} (hx : T ≤ x) (n : ℕ) :
    |h (x + (n : ℝ)) - h x| ≤ (n : ℝ) * ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : T ≤ x + (n : ℝ) := hx.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
    have hunit := hlocal (x + (n : ℝ)) ht 1 ⟨zero_le_one, le_rfl⟩
    have hunit' : |h (x + ((n + 1 : ℕ) : ℝ)) - h (x + (n : ℝ))| ≤ ε := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hunit
    calc
      |h (x + ((n + 1 : ℕ) : ℝ)) - h x| ≤
          |h (x + ((n + 1 : ℕ) : ℝ)) - h (x + (n : ℝ))| +
            |h (x + (n : ℝ)) - h x| := abs_sub_le _ _ _
      _ ≤ ε + (n : ℝ) * ε := add_le_add hunit' ih
      _ = ((n + 1 : ℕ) : ℝ) * ε := by rw [Nat.cast_add, Nat.cast_one]; ring

/-- Uniform bounds on shifts in `[0,1]` extend to all nonnegative distances.
A nonnegative bound suffices, so the zero-bound case is included. -/
theorem abs_sub_le_linear_of_uniform_shift {h : ℝ → ℝ} {ε T : ℝ}
    (hε : 0 ≤ ε)
    (hlocal : ∀ t : ℝ, T ≤ t → ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |h (t + v) - h t| ≤ ε) {x y : ℝ} (hx : T ≤ x) (hxy : x ≤ y) :
    |h y - h x| ≤ ε * (y - x + 1) := by
  let n : ℕ := Nat.floor (y - x)
  let r : ℝ := (y - x) - (n : ℝ)
  have hnle : (n : ℝ) ≤ y - x := Nat.floor_le (sub_nonneg.mpr hxy)
  have hr : r ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hnle, (Nat.self_sub_floor_lt_one (y - x)).le⟩
  have hmid : T ≤ x + (n : ℝ) := hx.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have hfrac := hlocal (x + (n : ℝ)) hmid r hr
  have hend : (x + (n : ℝ)) + r = y := by dsimp [r]; ring
  rw [hend] at hfrac
  have hsteps := abs_sub_le_nat_mul_of_uniform_shift hlocal hx n
  calc
    |h y - h x| ≤ |h y - h (x + (n : ℝ))| + |h (x + (n : ℝ)) - h x| :=
      abs_sub_le _ _ _
    _ ≤ ε + (n : ℝ) * ε := add_le_add hfrac hsteps
    _ = ε * ((n : ℝ) + 1) := by ring
    _ ≤ ε * (y - x + 1) := mul_le_mul_of_nonneg_left (add_le_add hnle le_rfl) hε

end CriticalTrees.Probability
