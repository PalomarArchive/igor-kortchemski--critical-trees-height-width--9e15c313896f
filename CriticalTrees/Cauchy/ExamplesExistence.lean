module

public import CriticalTrees.Cauchy.ExamplesAnalysis
public import CriticalTrees.Cauchy.LocalCauchy
public import CriticalTrees.Law.UnaryCompletion
public import CriticalTrees.Probability.IntegralRatio

/-! # Critical laws with a prescribed integrable local-Cauchy tail -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace CriticalTrees.Cauchy

theorem exists_critical_with_tailWeights (w : ℕ → ℝ≥0∞) (hw0 : w 0 = 0)
    (hw : (∑' n : ℕ, (n : ℝ≥0∞) * w n) ≤ 1) :
    ∃ μ : PMF ℕ, Law.IsCritical μ ∧ ∀ n : ℕ, 2 ≤ n → μ n = w n := by
  let E : ℝ≥0∞ := ∑' n : ℕ, ((n - 1 : ℕ) : ℝ≥0∞) * w n
  let ν : ℕ → ℝ≥0∞ := fun n => w n + if n = 0 then E else 0
  have hm : (∑' n : ℕ, (n : ℝ≥0∞) * w n) = ∑' n : ℕ, ν n := by
    calc
      _ = ∑' n : ℕ, (w n + ((n - 1 : ℕ) : ℝ≥0∞) * w n) := by
        apply tsum_congr
        intro n
        cases n with
        | zero => simp [hw0]
        | succ n => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
                    exact add_comm _ _
      _ = _ := by simp only [ν, E, ENNReal.tsum_add, tsum_ite_eq]
  have hν : (∑' n : ℕ, ν n) ≤ 1 := hm ▸ hw
  have hmoment : (∑' n : ℕ, (n : ℝ≥0∞) * ν n) = ∑' n : ℕ, ν n := by
    rw [← hm]
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst n
      simp
    · simp [ν, hn]
  refine ⟨Law.unaryCompletion ν hν, Law.unaryCompletion_critical ν hν hmoment, ?_⟩
  intro n hn
  rw [Law.unaryCompletion_apply_of_ne_one ν hν n (by omega)]
  simp only [ν, show n ≠ 0 by omega, ite_false, add_zero]

theorem tsum_nat_tail_eq_shift {d : ℕ → ℝ} (hd : Summable d) (N : ℕ) :
    (∑' n : ℕ, if N ≤ n then d n else 0) = ∑' j : ℕ, d (j + N) := by
  classical
  have hs : Summable (fun n : ℕ => if N ≤ n then d n else 0) := by
    apply (hd.indicator (Set.Ici N)).congr
    intro n
    simp only [Set.indicator_apply, Set.mem_Ici]
  have hsplit := hs.sum_add_tsum_nat_add N
  have hz : (∑ j ∈ Finset.range N, if N ≤ j then d j else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact ite_eq_right (by have := Finset.mem_range.mp hj; omega)
  rw [hz, zero_add] at hsplit
  rw [← hsplit]
  apply tsum_congr
  intro j
  exact ite_eq_left (by omega)

/-- A measurable eventually positive slowly varying profile with summable
`L(n)/n` is realized exactly beyond a finite cutoff by a critical law. -/
theorem exists_isLocalCauchy_of_summable_profile (L : ℝ → ℝ)
    (hmeas : Measurable L) (hpos : ∀ᶠ x : ℝ in atTop, 0 < L x)
    (hL : StableTrees.SlowlyVarying L)
    (hs : Summable (fun n : ℕ => L n / (n : ℝ))) :
    ∃ μ : PMF ℕ, IsLocalCauchy μ ∧
      (∀ᶠ n : ℕ in atTop, localMassCoefficient μ n = L n) := by
  classical
  let d : ℕ → ℝ := fun n => L n / (n : ℝ)
  have htail : Tendsto (fun N : ℕ => ∑' j : ℕ, d (j + N)) atTop (𝓝 0) :=
    tendsto_sum_nat_add d
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (htail.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨P, hP⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hpos)
  let N : ℕ := max 2 (max M P)
  have hN2 : 2 ≤ N := le_max_left _ _
  have hNM : M ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hNP : P ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  let w : ℕ → ℝ≥0∞ := fun n => if N ≤ n then ENNReal.ofReal (L n / (n : ℝ)^2) else 0
  have hw0 : w 0 = 0 := by simp only [w, ite_eq_right (by omega : ¬ N ≤ 0)]
  have hdnonneg : ∀ n : ℕ, 0 ≤ (if N ≤ n then d n else 0) := by
    intro n
    split_ifs with hn
    · exact div_nonneg (hP n (hNP.trans hn)).le (Nat.cast_nonneg _)
    · exact le_rfl
  have hds : Summable (fun n : ℕ => if N ≤ n then d n else 0) := by
    apply (hs.indicator (Set.Ici N)).congr
    intro n
    simp only [Set.indicator_apply, Set.mem_Ici, d]
  have hmoment : (∑' n : ℕ, (n : ℝ≥0∞) * w n) =
      ENNReal.ofReal (∑' j : ℕ, d (j + N)) := by
    rw [← tsum_nat_tail_eq_shift hs N, ENNReal.ofReal_tsum_of_nonneg hdnonneg hds]
    apply tsum_congr
    intro n
    by_cases hn : N ≤ n
    · have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      simp only [w, hn, ite_true, d]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      congr 1
      field_simp
    · simp [w, hn]
  have hw : (∑' n : ℕ, (n : ℝ≥0∞) * w n) ≤ 1 := by
    rw [hmoment]
    exact ENNReal.ofReal_le_one.mpr (hM N hNM).le
  obtain ⟨μ, hμ, hμw⟩ := exists_critical_with_tailWeights w hw0 hw
  have hmass : ∀ n : ℕ, N ≤ n → (μ n).toReal = L n / (n : ℝ)^2 := by
    intro n hn
    rw [hμw n (hN2.trans hn)]
    simp only [w, hn, ite_true]
    exact ENNReal.toReal_ofReal (div_nonneg (hP n (hNP.trans hn)).le (sq_nonneg _))
  have hcoeff : ∀ᶠ n : ℕ in atTop, localMassCoefficient μ n = L n := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    unfold localMassCoefficient
    rw [hmass n hn]
    field_simp
  let G : ℝ → ℝ := fun x => if (N : ℝ) ≤ x then L x else localMassProfile μ x
  have hGmeas : Measurable G :=
    hmeas.ite (measurableSet_le measurable_const measurable_id) (measurable_localMassProfile μ)
  have hGL : ∀ᶠ x : ℝ in atTop, G x = L x := by
    filter_upwards [eventually_ge_atTop (N : ℝ)] with x hx
    exact ite_eq_left hx
  have hGratio : Tendsto (fun x : ℝ => G x / L x) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hGL, hpos] with x hx hLx
    rw [hx, div_self hLx.ne']
  have hGslow := Probability.slowlyVarying_of_ratio_tendsto_one_of_eventually_pos hpos hL hGratio
  refine ⟨μ, ⟨hμ, G, hGmeas, ?_, hGslow, ?_⟩, hcoeff⟩
  · filter_upwards [hGL, hpos] with x hx hLx
    simpa only [hx] using hLx
  · intro n hn
    dsimp only [G]
    by_cases hNn : N ≤ n
    · rw [ite_eq_left (by exact_mod_cast hNn)]
      exact hmass n hNn
    · rw [ite_eq_right (by exact_mod_cast hNn)]
      simp only [localMassProfile, Nat.floor_natCast, localMassCoefficient]
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      field_simp

end CriticalTrees.Cauchy
