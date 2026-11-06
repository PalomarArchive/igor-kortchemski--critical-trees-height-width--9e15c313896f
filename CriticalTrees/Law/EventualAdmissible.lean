module

public import CriticalTrees.Law.Admissible
import Mathlib.Tactic

/-! # Eventually full offspring support gives all sufficiently large tree sizes -/

@[expose] public section

open Filter

namespace CriticalTrees.Law

theorem eventually_admissible_of_eventually_support (μ : PMF ℕ) (h0 : μ 0 ≠ 0)
    (hsupport : ∀ᶠ n : ℕ in atTop, μ n ≠ 0) :
    ∀ᶠ n : ℕ in atTop, Admissible μ n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsupport
  filter_upwards [eventually_ge_atTop (max (N + 1) 2)] with n hn
  have hk : 0 < n - 1 := by omega
  have h := admissible_comb μ (n - 1) 1 hk h0 (hN (n - 1) (by omega))
  convert h using 1
  omega

theorem admissibleAtTop_eq_atTop_of_eventually_support (μ : PMF ℕ) (h0 : μ 0 ≠ 0)
    (hsupport : ∀ᶠ n : ℕ in atTop, μ n ≠ 0) : admissibleAtTop μ = atTop := by
  exact inf_eq_left.mpr (le_principal_iff.mpr
    (eventually_admissible_of_eventually_support μ h0 hsupport))

end CriticalTrees.Law
