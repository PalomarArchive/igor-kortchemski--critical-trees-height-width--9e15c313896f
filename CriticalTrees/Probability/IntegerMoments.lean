module

public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Moment integrability for integer-valued probability laws
-/

@[expose] public section

open MeasureTheory

namespace CriticalTrees.Probability

/-- A finite absolute third moment gives integrability of the first moment. -/
theorem integrable_intCast_of_abs_cube {p : PMF ℤ}
    (h3 : Integrable (fun z : ℤ => |(z : ℝ)| ^ 3) p.toMeasure) :
    Integrable (fun z : ℤ => (z : ℝ)) p.toMeasure := by
  have h1 : Integrable (fun z : ℤ => ‖(z : ℝ)‖ ^ 1) p.toMeasure := by
    apply integrable_norm_pow_of_le (p := 1) (q := 3)
      (measurable_of_countable _).aestronglyMeasurable
    · omega
    · simpa [Real.norm_eq_abs] using h3
  apply (integrable_norm_iff (measurable_of_countable _).aestronglyMeasurable).mp
  simpa using h1

/-- A finite absolute third moment gives integrability of the second moment. -/
theorem integrable_intCast_sq_of_abs_cube {p : PMF ℤ}
    (h3 : Integrable (fun z : ℤ => |(z : ℝ)| ^ 3) p.toMeasure) :
    Integrable (fun z : ℤ => (z : ℝ) ^ 2) p.toMeasure := by
  have h2 : Integrable (fun z : ℤ => ‖(z : ℝ)‖ ^ 2) p.toMeasure := by
    apply integrable_norm_pow_of_le (p := 2) (q := 3)
      (measurable_of_countable _).aestronglyMeasurable
    · omega
    · simpa [Real.norm_eq_abs] using h3
  simpa [Real.norm_eq_abs, sq_abs] using h2

/-- Centering an integrable second moment preserves integrability. -/
theorem integrable_centered_sq {p : PMF ℤ} {m : ℝ}
    (h1 : Integrable (fun z : ℤ => (z : ℝ)) p.toMeasure)
    (h2 : Integrable (fun z : ℤ => (z : ℝ) ^ 2) p.toMeasure) :
    Integrable (fun z : ℤ => ((z : ℝ) - m) ^ 2) p.toMeasure := by
  have heq : (fun z : ℤ => ((z : ℝ) - m) ^ 2) =
      fun z : ℤ => (z : ℝ) ^ 2 - (2 * m) * (z : ℝ) + m ^ 2 := by
    funext z
    ring
  rw [heq]
  exact (h2.sub (h1.const_mul (2 * m))).add (integrable_const (m ^ 2))

/-- Centering preserves absolute third-moment integrability. -/
theorem integrable_centered_abs_cube {p : PMF ℤ} {m : ℝ}
    (h3 : Integrable (fun z : ℤ => |(z : ℝ)| ^ 3) p.toMeasure) :
    Integrable (fun z : ℤ => |(z : ℝ) - m| ^ 3) p.toMeasure := by
  have hbound : ∀ z : ℤ, |(z : ℝ) - m| ^ 3 ≤
      4 * (|(z : ℝ)| ^ 3 + |m| ^ 3) := by
    intro z
    have hpow := add_pow_le (abs_nonneg (z : ℝ)) (abs_nonneg m) 3
    calc
      |(z : ℝ) - m| ^ 3 ≤ (|(z : ℝ)| + |m|) ^ 3 := by
        gcongr
        simpa using abs_sub_le (z : ℝ) 0 m
      _ ≤ 4 * (|(z : ℝ)| ^ 3 + |m| ^ 3) := by
        norm_num at hpow ⊢
        exact hpow
  have hmajor : Integrable (fun z : ℤ => 4 * (|(z : ℝ)| ^ 3 + |m| ^ 3))
      p.toMeasure := by
    exact (h3.add (integrable_const (|m| ^ 3))).const_mul 4
  apply hmajor.mono' (measurable_of_countable _).aestronglyMeasurable
  filter_upwards with z
  simpa [Real.norm_eq_abs, abs_nonneg] using hbound z

/-- The centered absolute third moment is bounded by the raw moment and the center. -/
theorem integral_centered_abs_cube_le {p : PMF ℤ} {m : ℝ}
    (h3 : Integrable (fun z : ℤ => |(z : ℝ)| ^ 3) p.toMeasure) :
    ∫ z : ℤ, |(z : ℝ) - m| ^ 3 ∂p.toMeasure ≤
      4 * ((∫ z : ℤ, |(z : ℝ)| ^ 3 ∂p.toMeasure) + |m| ^ 3) := by
  have hcenter := integrable_centered_abs_cube (m := m) h3
  have hmajor : Integrable (fun z : ℤ => 4 * (|(z : ℝ)| ^ 3 + |m| ^ 3))
      p.toMeasure := (h3.add (integrable_const (|m| ^ 3))).const_mul 4
  have hpoint : ∀ z : ℤ, |(z : ℝ) - m| ^ 3 ≤
      4 * (|(z : ℝ)| ^ 3 + |m| ^ 3) := by
    intro z
    have hpow := add_pow_le (abs_nonneg (z : ℝ)) (abs_nonneg m) 3
    calc
      |(z : ℝ) - m| ^ 3 ≤ (|(z : ℝ)| + |m|) ^ 3 := by
        gcongr
        simpa using abs_sub_le (z : ℝ) 0 m
      _ ≤ 4 * (|(z : ℝ)| ^ 3 + |m| ^ 3) := by
        norm_num at hpow ⊢
        exact hpow
  have hmono := integral_mono_ae hcenter hmajor (ae_of_all _ hpoint)
  calc
    _ ≤ ∫ z : ℤ, 4 * (|(z : ℝ)| ^ 3 + |m| ^ 3) ∂p.toMeasure := hmono
    _ = 4 * ((∫ z : ℤ, |(z : ℝ)| ^ 3 ∂p.toMeasure) + |m| ^ 3) := by
      rw [integral_const_mul, integral_add h3 (integrable_const _), integral_const]
      simp

/-- Variance is the raw second moment minus the square of the mean. -/
theorem integral_centered_sq_eq_sub_mean_sq (p : PMF ℤ)
    (h1 : Integrable (fun z : ℤ => (z : ℝ)) p.toMeasure)
    (h2 : Integrable (fun z : ℤ => (z : ℝ) ^ 2) p.toMeasure) :
    ∫ z : ℤ, ((z : ℝ) - (∫ x : ℤ, (x : ℝ) ∂p.toMeasure)) ^ 2 ∂p.toMeasure =
      (∫ z : ℤ, (z : ℝ) ^ 2 ∂p.toMeasure) -
        (∫ z : ℤ, (z : ℝ) ∂p.toMeasure) ^ 2 := by
  let hmean : ℝ := ∫ x : ℤ, (x : ℝ) ∂p.toMeasure
  have hmul : Integrable (fun z : ℤ => (2 * hmean) * (z : ℝ)) p.toMeasure :=
    h1.const_mul _
  calc
    _ = ∫ z : ℤ, ((z : ℝ) ^ 2 - (2 * hmean) * (z : ℝ) + hmean ^ 2)
        ∂p.toMeasure := by
          apply integral_congr_ae
          filter_upwards with z
          simp only [hmean]
          ring
    _ = (∫ z : ℤ, (z : ℝ) ^ 2 - (2 * hmean) * (z : ℝ) ∂p.toMeasure) +
        (∫ _ : ℤ, hmean ^ 2 ∂p.toMeasure) := by
          have hsub : Integrable
              (fun z : ℤ => (z : ℝ) ^ 2 - (2 * hmean) * (z : ℝ)) p.toMeasure := by
            convert h2.sub hmul using 1
          exact integral_add hsub (integrable_const (hmean ^ 2))
    _ = ((∫ z : ℤ, (z : ℝ) ^ 2 ∂p.toMeasure) -
        (2 * hmean) * (∫ z : ℤ, (z : ℝ) ∂p.toMeasure)) +
        (∫ _ : ℤ, hmean ^ 2 ∂p.toMeasure) := by
          rw [integral_sub h2 hmul, integral_const_mul]
    _ = _ := by
          rw [integral_const]
          simp [hmean]
          ring

/-- The variance is bounded above by the raw second moment. -/
theorem variance_le_integral_sq (p : PMF ℤ)
    (h1 : Integrable (fun z : ℤ => (z : ℝ)) p.toMeasure)
    (h2 : Integrable (fun z : ℤ => (z : ℝ) ^ 2) p.toMeasure) :
    ∫ z : ℤ, ((z : ℝ) - (∫ x : ℤ, (x : ℝ) ∂p.toMeasure)) ^ 2 ∂p.toMeasure ≤
      ∫ z : ℤ, (z : ℝ) ^ 2 ∂p.toMeasure := by
  rw [integral_centered_sq_eq_sub_mean_sq p h1 h2]
  have hnonneg : 0 ≤ (∫ z : ℤ, (z : ℝ) ∂p.toMeasure) ^ 2 := sq_nonneg _
  linarith

/-- Adjacent atoms force a uniform lower bound on every centered second moment. -/
theorem centered_sq_lower_bound_of_adjacent_atoms (p : PMF ℤ) (m γ : ℝ)
    (h1 : Integrable (fun z : ℤ => (z : ℝ)) p.toMeasure)
    (h2 : Integrable (fun z : ℤ => (z : ℝ) ^ 2) p.toMeasure)
    (hγ0 : 0 ≤ γ) (hminus : γ ≤ (p (-1)).toReal) (hzero : γ ≤ (p 0).toReal) :
    γ / 2 ≤ ∫ z : ℤ, ((z : ℝ) - m) ^ 2 ∂p.toMeasure := by
  let g : ℤ → ℝ :=
    ({-1} : Set ℤ).indicator (fun _ => ((-1 : ℝ) - m) ^ 2) +
      ({0} : Set ℤ).indicator (fun _ => ((0 : ℝ) - m) ^ 2)
  have hg1 : Integrable
      (({-1} : Set ℤ).indicator (fun _ => ((-1 : ℝ) - m) ^ 2)) p.toMeasure := by
    rw [integrable_indicator_iff (measurableSet_singleton (-1 : ℤ))]
    exact integrableOn_const
  have hg2 : Integrable
      (({0} : Set ℤ).indicator (fun _ => ((0 : ℝ) - m) ^ 2)) p.toMeasure := by
    rw [integrable_indicator_iff (measurableSet_singleton (0 : ℤ))]
    exact integrableOn_const
  have hg : Integrable g p.toMeasure := by
    exact hg1.add hg2
  have hf : Integrable (fun z : ℤ => ((z : ℝ) - m) ^ 2) p.toMeasure :=
    integrable_centered_sq h1 h2
  have hpoint : ∀ z, g z ≤ ((z : ℝ) - m) ^ 2 := by
    intro z
    by_cases hz1 : z = -1
    · subst z
      simp [g]
    · by_cases hz0 : z = 0
      · subst z
        simp [g]
      · simp [g, hz1, hz0, sq_nonneg]
  have hmono := integral_mono_ae hg hf (ae_of_all _ hpoint)
  have hgintegral : ∫ z : ℤ, g z ∂p.toMeasure =
      (p (-1)).toReal * ((-1 : ℝ) - m) ^ 2 + (p 0).toReal * (0 - m) ^ 2 := by
    rw [show g = fun z : ℤ =>
      ({-1} : Set ℤ).indicator (fun _ => ((-1 : ℝ) - m) ^ 2) z +
        ({0} : Set ℤ).indicator (fun _ => ((0 : ℝ) - m) ^ 2) z by rfl]
    rw [integral_add hg1 hg2]
    rw [integral_indicator_const _ (measurableSet_singleton (-1 : ℤ)),
      integral_indicator_const _ (measurableSet_singleton (0 : ℤ))]
    simp [PMF.toMeasure_apply_singleton, measureReal_def]
  calc
    γ / 2 ≤ γ * (((-1 : ℝ) - m) ^ 2 + (0 - m) ^ 2) := by
      have hs := sq_nonneg (m + 1 / 2)
      nlinarith
    _ ≤ (p (-1)).toReal * ((-1 : ℝ) - m) ^ 2 +
        (p 0).toReal * (0 - m) ^ 2 := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right hminus (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hzero (sq_nonneg _))
    _ = ∫ z : ℤ, g z ∂p.toMeasure := hgintegral.symm
    _ ≤ ∫ z : ℤ, ((z : ℝ) - m) ^ 2 ∂p.toMeasure := hmono

end CriticalTrees.Probability
