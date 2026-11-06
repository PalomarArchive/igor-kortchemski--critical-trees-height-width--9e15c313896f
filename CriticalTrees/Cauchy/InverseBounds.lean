module

public import CriticalTrees.Cauchy.GenerationIntegral
public import CriticalTrees.Cauchy.InverseIntegral
public import CriticalTrees.Probability.AntitoneSumIntegral

/-! # Corrected inverse-survival bounds, with the endpoint term retained

The strict inequalities of source `lem:2` hold for positive indices. The
printed left-endpoint sum comparison is replaced by its correct version with
an initial term, which is absorbed into the constant uniformly for `n≥1`.
-/

@[expose] public section

namespace CriticalTrees.Cauchy

theorem survival_le_inverse_nat (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) (n : ℕ) :
    survival μ n ≤ inverseSurvivalScale μ n := by
  have hq : survival μ n ∈ Set.Ioc (0 : ℝ) 1 := ⟨survival_pos μ hm n, survival_le_one μ n⟩
  have hbound : (n : ℝ) ≤ survivalScale μ (survival μ n) := by
    by_cases hn : n = 0
    · simp [hn]
    · exact (nat_lt_survivalScale_survival μ hm hne n (by omega)).le
  have h := (strictAntiOn_inverseSurvivalScale μ hm hne).antitoneOn (Nat.cast_nonneg n)
    (survivalScale_nonneg μ hm hne hq) hbound
  rwa [inverse_survivalScale μ hm hne hq] at h

theorem antitoneOn_ell_inverse (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    AntitoneOn (fun x => ell μ (inverseSurvivalScale μ x)) (Set.Ici 0) := by
  intro x hx y hy hxy
  exact monotoneOn_ell μ hm
    ⟨(inverseSurvivalScale_mem μ y).1.le, (inverseSurvivalScale_mem μ y).2⟩
    ⟨(inverseSurvivalScale_mem μ x).1.le, (inverseSurvivalScale_mem μ x).2⟩
    ((strictAntiOn_inverseSurvivalScale μ hm hne).antitoneOn hx hy hxy)

theorem sum_ell_survival_le_log_inverse (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (hne : μ 1 ≠ 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, ell μ (survival μ i)) ≤
      (μ 0).toReal - Real.log (inverseSurvivalScale μ n) := by
  have hsum : (∑ i ∈ Finset.range n, ell μ (survival μ i)) ≤
      ∑ i ∈ Finset.range n, ell μ (inverseSurvivalScale μ i) := by
    apply Finset.sum_le_sum
    intro i _
    exact monotoneOn_ell μ hm ⟨survival_nonneg μ i, survival_le_one μ i⟩
      ⟨(inverseSurvivalScale_mem μ i).1.le, (inverseSurvivalScale_mem μ i).2⟩
      (survival_le_inverse_nat μ hm hne i)
  have hcomp := Probability.antitone_sum_range_le_add_integral n
    ((antitoneOn_ell_inverse μ hm hne).mono (fun _ hx => hx.1))
    (ell_nonneg μ hm (inverseSurvivalScale_mem μ n).1.le (inverseSurvivalScale_mem μ n).2)
  rw [inverseSurvivalScale_zero μ hm hne, ell_one, integral_ell_inverse μ hm hne (Nat.cast_nonneg n)] at hcomp
  exact hsum.trans (by simpa only [sub_eq_add_neg] using hcomp)

theorem inverseSurvivalScale_one_lt_one (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    inverseSurvivalScale μ 1 < 1 := by
  have h := strictAntiOn_inverseSurvivalScale μ hm hne
    (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (show (1 : ℝ) ∈ Set.Ici 0 from zero_le_one) zero_lt_one
  rwa [inverseSurvivalScale_zero μ hm hne] at h

theorem inverse_survival_bounds (μ : PMF ℕ) (hm : Law.IsCritical μ) (hne : μ 1 ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) < survivalScale μ (survival μ n) ∧
      survivalScale μ (survival μ n) <
        (n : ℝ) - C * Real.log (inverseSurvivalScale μ n) := by
  let b := (μ 0).toReal
  let C₀ := 2 / (1 - b) ^ 2
  let a := -Real.log (inverseSurvivalScale μ 1)
  have ha : 0 < a := neg_pos.mpr (Real.log_neg (inverseSurvivalScale_mem μ 1).1
    (inverseSurvivalScale_one_lt_one μ hm hne))
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hC₀ : 0 < C₀ := div_pos (by norm_num) (pow_pos (sub_pos.mpr (zero_atom_lt_one μ hm)) 2)
  let C := C₀ * (1 + b / a)
  have hC : 0 < C := mul_pos hC₀ (by positivity)
  refine ⟨C, hC, fun n hn => ⟨nat_lt_survivalScale_survival μ hm hne n hn, ?_⟩⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hF : inverseSurvivalScale μ n ≤ inverseSurvivalScale μ 1 :=
    (strictAntiOn_inverseSurvivalScale μ hm hne).antitoneOn zero_le_one (Nat.cast_nonneg n) hnR
  have hlog : a ≤ -Real.log (inverseSurvivalScale μ n) :=
    neg_le_neg (Real.log_le_log (inverseSurvivalScale_mem μ n).1 hF)
  have hbnd : b ≤ (b / a) * (-Real.log (inverseSurvivalScale μ n)) := by
    calc
      _ = (b / a) * a := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (div_nonneg hb ha.le)
  have hupper := (survivalScale_survival_lt_sum μ hm hne n hn).trans_le
    (add_le_add (le_refl (n : ℝ)) (mul_le_mul_of_nonneg_left (sum_ell_survival_le_log_inverse μ hm hne n) hC₀.le))
  have hprod := mul_le_mul_of_nonneg_left hbnd hC₀.le
  change survivalScale μ (survival μ n) < (n : ℝ) - C * Real.log (inverseSurvivalScale μ n)
  dsimp [C]
  change survivalScale μ (survival μ n) < (n : ℝ) + C₀ * (b - Real.log (inverseSurvivalScale μ n)) at hupper
  nlinarith only [hupper, hprod]

end CriticalTrees.Cauchy
