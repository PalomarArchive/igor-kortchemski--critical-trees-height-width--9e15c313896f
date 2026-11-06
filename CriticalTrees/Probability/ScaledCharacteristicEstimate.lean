module

public import CriticalTrees.Probability.CenteredCharacteristic
public import CriticalTrees.Probability.UniformIntegerMoments

/-! # Uniform rescaled characteristic-function estimates -/

@[expose] public section

open MeasureTheory

namespace CriticalTrees.Probability

/-- Rescaling the actual characteristic-power estimate. The standard deviation
is explicit here, so the algebraic normalization is independent of moment bounds. -/
theorem scaled_characteristic_estimate (p : PMF ℤ)
    (h3 : Integrable (fun z : ℤ => |(z : ℝ)| ^ 3) p.toMeasure)
    {γ d σ : ℝ} (hγ : 0 ≤ γ)
    (ha : γ ≤ (p (-1)).toReal) (hb : γ ≤ (p 0).toReal)
    (hd : 0 ≤ d) (hdγ : d ≤ γ / Real.pi ^ 2)
    (hdv : d ≤ integerVariance p / 2)
    (hσ : σ ^ 2 = integerVariance p) (hσpos : 0 < σ)
    (n : ℕ) (hn : 2 ≤ n) (t : ℝ)
    (ht : |t| ≤ Real.pi * (σ * Real.sqrt n)) :
    ‖centeredIntegerCharFun p (t / (σ * Real.sqrt n)) ^ n -
        (Real.exp (-(t ^ 2 / 2)) : ℂ)‖ ≤
      (1 / Real.sqrt n) *
        ((integerCentralThird p / σ ^ 3) * |t| ^ 3 + (1 / 4 : ℝ) * |t| ^ 4) *
        Real.exp (-(d / (2 * σ ^ 2) * t ^ 2)) := by
  let r : ℝ := Real.sqrt n
  let u : ℝ := t / (σ * r)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hrpos : 0 < r := Real.sqrt_pos.2 hnpos
  have hr2 : r ^ 2 = (n : ℝ) := Real.sq_sqrt hnpos.le
  have hσne := ne_of_gt hσpos
  have hrne := ne_of_gt hrpos
  have hnne := ne_of_gt hnpos
  have hm : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  have hmR : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hm
  have hhalf : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by linarith
  have htu : |u| ≤ Real.pi := by
    dsimp [u]
    rw [abs_div, abs_of_pos (mul_pos hσpos hrpos)]
    exact (div_le_iff₀ (mul_pos hσpos hrpos)).2 ht
  have hnu : (n : ℝ) * u ^ 2 = t ^ 2 / σ ^ 2 := by
    dsimp [u]
    rw [← hr2]
    field_simp [hσne, hrne, hnne]
  have hsq : integerVariance p * u ^ 2 = t ^ 2 / (n : ℝ) := by
    rw [← hσ, ← hr2]
    dsimp [u]
    field_simp [hσne, hrne, hnne]
  have hgauss : (Real.exp (-(integerVariance p * u ^ 2 / 2)) : ℂ) ^ n =
      (Real.exp (-(t ^ 2 / 2)) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2
    rw [hsq]
    field_simp [hσne, hrne, hnne]
  have hexp : (Real.exp (-(d * u ^ 2))) ^ (n - 1) ≤
      Real.exp (-(d / (2 * σ ^ 2) * t ^ 2)) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have heq : d / (2 * σ ^ 2) * t ^ 2 = (n : ℝ) / 2 * (d * u ^ 2) := by
      calc
        _ = d / 2 * (t ^ 2 / σ ^ 2) := by ring
        _ = d / 2 * ((n : ℝ) * u ^ 2) := by rw [hnu]
        _ = _ := by ring
    have hh := mul_le_mul_of_nonneg_right hhalf (mul_nonneg hd (sq_nonneg u))
    rw [heq]
    nlinarith
  have hcubic : (n : ℝ) * (|u| ^ 3 * integerCentralThird p) =
      (1 / r) * ((integerCentralThird p / σ ^ 3) * |t| ^ 3) := by
    dsimp [u]
    rw [abs_div, abs_of_pos (mul_pos hσpos hrpos), ← hr2]
    field_simp [hσne, hrne, hnne]
  have hquart : (n : ℝ) * (integerVariance p * u ^ 2 / 2) ^ 2 =
      (1 / (n : ℝ)) * ((1 / 4 : ℝ) * |t| ^ 4) := by
    rw [hsq, show |t| ^ 4 = t ^ 4 by
      calc
        |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
        _ = (t ^ 2) ^ 2 := by rw [sq_abs]
        _ = t ^ 4 := by ring]
    field_simp [hσne, hrne, hnne]; ring
  have hrle : r ≤ (n : ℝ) := by
    have hrone : 1 ≤ r := Real.one_le_sqrt.2 (by linarith)
    nlinarith
  have hinv : 1 / (n : ℝ) ≤ 1 / r := one_div_le_one_div_of_le hrpos hrle
  have hpoly : (n : ℝ) *
      (|u| ^ 3 * integerCentralThird p + (integerVariance p * u ^ 2 / 2) ^ 2) ≤
      (1 / r) * ((integerCentralThird p / σ ^ 3) * |t| ^ 3 +
        (1 / 4 : ℝ) * |t| ^ 4) := by
    rw [mul_add, hcubic, hquart, mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hinv (by positivity))
  have hbase := norm_centeredIntegerCharFun_pow_sub_gaussian_pow_le p h3
    hγ ha hb hd hdγ hdv htu (n - 1)
  rw [hm, hmR, hgauss] at hbase
  apply hbase.trans
  calc
    _ = ((n : ℝ) * (|u| ^ 3 * integerCentralThird p +
        (integerVariance p * u ^ 2 / 2) ^ 2)) *
        (Real.exp (-(d * u ^ 2))) ^ (n - 1) := by ring
    _ ≤ ((1 / r) * ((integerCentralThird p / σ ^ 3) * |t| ^ 3 +
        (1 / 4 : ℝ) * |t| ^ 4)) *
        Real.exp (-(d / (2 * σ ^ 2) * t ^ 2)) := by
      apply mul_le_mul hpoly hexp
      · positivity
      · exact mul_nonneg (by positivity)
          (add_nonneg (mul_nonneg (div_nonneg (integerCentralThird_nonneg p)
            (pow_nonneg hσpos.le _)) (by positivity)) (by positivity))

/-- Uniform constants are selected before the law. All moment hypotheses refer
to the actual raw moments of that law. -/
theorem exists_uniform_scaled_characteristic_estimate
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∃ B : ℝ, 0 ≤ B ∧ ∃ D : ℝ, 0 ≤ D ∧
      ∀ (p : PMF ℤ),
        Integrable (fun z : ℤ => |(z : ℝ)| ^ 3) p.toMeasure →
        γ ≤ (p (-1)).toReal → γ ≤ (p 0).toReal →
        (∫ z : ℤ, (z : ℝ) ^ 2 ∂p.toMeasure) ≤ α →
        (∫ z : ℤ, |(z : ℝ)| ^ 3 ∂p.toMeasure) ≤ β →
        ∀ (n : ℕ), 2 ≤ n → ∀ (t : ℝ),
          |t| ≤ Real.pi * (Real.sqrt (integerVariance p) * Real.sqrt n) →
          ‖centeredIntegerCharFun p
              (t / (Real.sqrt (integerVariance p) * Real.sqrt n)) ^ n -
              (Real.exp (-(t ^ 2 / 2)) : ℂ)‖ ≤
            (1 / Real.sqrt n) * (B * |t| ^ 3 + D * |t| ^ 4) *
              Real.exp (-(c * t ^ 2)) := by
  let s : ℝ := Real.sqrt (γ / 2)
  let d : ℝ := min (γ / Real.pi ^ 2) (γ / 4)
  let C : ℝ := 4 * (β + (1 + β) ^ 3)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨d / (2 * α), by positivity, C / s ^ 3, by positivity,
    1 / 4, by norm_num, ?_⟩
  intro p h3 ha hb hsecond hthird n hn t ht
  have h1 := integrable_intCast_of_abs_cube h3
  have h2 := integrable_intCast_sq_of_abs_cube h3
  have hvlo : γ / 2 ≤ integerVariance p :=
    centered_sq_lower_bound_of_adjacent_atoms p (integerMean p) γ h1 h2 hγ.le ha hb
  have hvhi : integerVariance p ≤ α := (variance_le_integral_sq p h1 h2).trans hsecond
  let σ : ℝ := Real.sqrt (integerVariance p)
  have hvpos : 0 < integerVariance p := lt_of_lt_of_le (by positivity) hvlo
  have hσpos : 0 < σ := Real.sqrt_pos.2 hvpos
  have hσ : σ ^ 2 = integerVariance p := Real.sq_sqrt hvpos.le
  have hsσ : s ≤ σ := Real.sqrt_le_sqrt hvlo
  have hM : integerCentralThird p ≤ C := centered_third_moment_le_uniform p h3 hthird
  have hB : integerCentralThird p / σ ^ 3 ≤ C / s ^ 3 :=
    div_le_div₀ hC hM (pow_pos hs 3) (pow_le_pow_left₀ hs.le hsσ 3)
  have hdγ : d ≤ γ / Real.pi ^ 2 := min_le_left _ _
  have hdv : d ≤ integerVariance p / 2 :=
    (min_le_right _ _).trans (by linarith)
  have hc : d / (2 * α) ≤ d / (2 * σ ^ 2) := by
    apply div_le_div_of_nonneg_left hd.le (by positivity)
    nlinarith [hσ]
  have he : Real.exp (-(d / (2 * σ ^ 2) * t ^ 2)) ≤
      Real.exp (-(d / (2 * α) * t ^ 2)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hc (sq_nonneg t)))
  have hpoly : (1 / Real.sqrt n) *
      ((integerCentralThird p / σ ^ 3) * |t| ^ 3 + (1 / 4 : ℝ) * |t| ^ 4) ≤
      (1 / Real.sqrt n) * ((C / s ^ 3) * |t| ^ 3 + (1 / 4 : ℝ) * |t| ^ 4) :=
    mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hB (by positivity)) le_rfl) (by positivity)
  apply (scaled_characteristic_estimate p h3 hγ.le ha hb hd.le hdγ hdv hσ hσpos n hn t ht).trans
  apply mul_le_mul hpoly he
  · positivity
  · positivity

end CriticalTrees.Probability
