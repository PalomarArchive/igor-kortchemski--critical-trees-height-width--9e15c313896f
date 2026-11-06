module

public import CriticalTrees.Cauchy.LocalCauchyDefinitions
public import CriticalTrees.Probability.SlowVariationPotter
import Mathlib.Tactic

/-! # An integrable power bound for the actual offspring-tail kernels -/

@[expose] public section

open Filter MeasureTheory

namespace CriticalTrees.Cauchy

theorem exists_tail_kernel_bound (μ : PMF ℕ) (L : ℝ → ℝ) (hmeas : Measurable L)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x) (hL : StableTrees.SlowlyVarying L)
    (hmass : ∀ k : ℕ, 1 ≤ k → (μ k).toReal = L k / (k : ℝ)^2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 1 ≤ t →
      ‖(n : ℝ)^2 * (μ (Nat.floor (t * (n : ℝ)))).toReal / L n‖ ≤
        C * t ^ (-3 / 2 : ℝ) := by
  obtain ⟨A, B, hA, _, hpotter⟩ := Probability.exists_slowlyVarying_potter_upper hmeas hpos hL
    (ε := (1 / 2 : ℝ)) (by norm_num)
  refine ⟨4 * A, mul_pos (by norm_num) hA, ?_⟩
  have hBn : ∀ᶠ n : ℕ in atTop, B ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)
  have hLn : ∀ᶠ n : ℕ in atTop, 0 < L n := tendsto_natCast_atTop_atTop.eventually hpos
  filter_upwards [hBn, hLn, eventually_ge_atTop 1] with n hnB hnL hn1
  intro t ht
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have htpos : 0 < t := zero_lt_one.trans_le ht
  let k : ℕ := Nat.floor (t * (n : ℝ))
  have hnk : n ≤ k := Nat.le_floor (by nlinarith)
  have hk1 : 1 ≤ k := hn1.trans hnk
  have hk : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkone : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkle : (k : ℝ) ≤ t * (n : ℝ) := Nat.floor_le (mul_nonneg htpos.le hn.le)
  have hklt : t * (n : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhalf : t * (n : ℝ) / 2 ≤ (k : ℝ) := by linarith
  have hfrac : (n : ℝ) / k ≤ 2 / t := (div_le_div_iff₀ hk htpos).mpr (by nlinarith)
  have hpows : ((n : ℝ) / k)^2 ≤ (2 / t)^2 :=
    pow_le_pow_left₀ (div_nonneg hn.le hk.le) hfrac 2
  have hrle : (k : ℝ) / n ≤ t := (div_le_iff₀ hn).mpr hkle
  have hratio : L k / L n ≤ A * t ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ A * ((k : ℝ) / n) ^ (1 / 2 : ℝ) :=
        hpotter n k hnB (by exact_mod_cast hnk)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg hk.le hn.le) hrle (by norm_num)) hA.le
  have heq : (n : ℝ)^2 * (μ k).toReal / L n = (L k / L n) * ((n : ℝ) / k)^2 := by
    rw [hmass k hk1]
    field_simp
  have hnonneg : 0 ≤ (n : ℝ)^2 * (μ k).toReal / L n := by positivity
  change ‖(n : ℝ)^2 * (μ k).toReal / L n‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, heq]
  calc
    _ ≤ (A * t ^ (1 / 2 : ℝ)) * (2 / t)^2 :=
      mul_le_mul hratio hpows (sq_nonneg _) (mul_nonneg hA.le (Real.rpow_nonneg htpos.le _))
    _ = (4 * A) * t ^ (-3 / 2 : ℝ) := by
      rw [show (-3 / 2 : ℝ) = (1 / 2 : ℝ) - 2 by norm_num,
        Real.rpow_sub htpos, Real.rpow_two]
      field_simp
      ring

end CriticalTrees.Cauchy
