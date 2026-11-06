module

public import CriticalTrees.Cauchy.LocalCauchyDefinitions
public import CriticalTrees.Law.EventualAdmissible
import Mathlib.Tactic

/-! # Semantic consequences of the explicit local-Cauchy assumption -/

@[expose] public section

open Filter MeasureTheory

namespace CriticalTrees.Cauchy

theorem measurable_localMassProfile (μ : PMF ℕ) : Measurable (localMassProfile μ) :=
  (measurable_of_countable (localMassCoefficient μ)).comp Nat.measurable_floor

theorem localMassProfile_nonneg (μ : PMF ℕ) (x : ℝ) : 0 ≤ localMassProfile μ x := by
  unfold localMassProfile localMassCoefficient
  positivity

theorem isLocalCauchy_of_profile (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (hL : StableTrees.SlowlyVarying (localMassProfile μ)) : IsLocalCauchy μ := by
  have hnz : ∀ᶠ x : ℝ in atTop, localMassProfile μ x ≠ 0 :=
    Probability.eventually_ne_zero_of_self_div_tendsto (by simpa only [one_mul] using hL 1 zero_lt_one)
  refine ⟨hm, localMassProfile μ, measurable_localMassProfile μ, ?_, hL, ?_⟩
  · filter_upwards [hnz] with x hx
    exact lt_of_le_of_ne (localMassProfile_nonneg μ x) hx.symm
  · intro n hn
    have hden : (n : ℝ)^2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (show n ≠ 0 by omega))
    simp only [localMassProfile, Nat.floor_natCast, localMassCoefficient]
    field_simp

theorem IsLocalCauchy.nonunary {μ : PMF ℕ} (hμ : IsLocalCauchy μ) : μ 1 ≠ 1 := by
  obtain ⟨_, L, _, _, hL, hmass⟩ := hμ
  exact nonunary_of_local_mass μ L hL hmass

theorem IsLocalCauchy.eventually_support {μ : PMF ℕ} (hμ : IsLocalCauchy μ) :
    ∀ᶠ n : ℕ in atTop, μ n ≠ 0 := by
  obtain ⟨_, L, _, hpos, _, hmass⟩ := hμ
  have hposNat : ∀ᶠ n : ℕ in atTop, 0 < L n := tendsto_natCast_atTop_atTop.eventually hpos
  filter_upwards [hposNat, eventually_ge_atTop 1] with n hn hn1
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < (μ n).toReal := by rw [hmass n hn1]; exact div_pos hn (pow_pos hnR 2)
  intro hz
  simp only [hz, ENNReal.toReal_zero, lt_self_iff_false] at hp

theorem IsLocalCauchy.admissibleAtTop_eq_atTop {μ : PMF ℕ} (hμ : IsLocalCauchy μ) :
    Law.admissibleAtTop μ = atTop :=
  Law.admissibleAtTop_eq_atTop_of_eventually_support μ
    (Law.zero_atom_ne_zero_of_critical hμ.1 hμ.nonunary) hμ.eventually_support

end CriticalTrees.Cauchy
