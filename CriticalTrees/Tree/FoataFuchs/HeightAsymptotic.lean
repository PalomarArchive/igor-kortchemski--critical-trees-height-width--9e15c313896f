module

public import CriticalTrees.Tree.FoataFuchs.HeightProbability
public import CriticalTrees.Probability.LogarithmicBlocks
public import CriticalTrees.Probability.GoodCoinParameters

/-! # Uniform logarithmic height estimates at fixed degree vectors -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology BigOperators

namespace CriticalTrees.FoataFuchs

noncomputable def shortHeightRate (M δ : ℝ) (coin : PMF Bool) (n : ℕ) : ℝ :=
  Real.exp (-(Probability.logarithmicBlockCount (2*M) δ n : ℝ) *
    (coin true).toReal ^ Probability.logarithmicBlockLength (2*M) n)

theorem shortHeightRate_tendsto_zero {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ)
    (coin : PMF Bool) (hq : Real.exp (-1/(4*(2*M))) ≤ (coin true).toReal) :
    Tendsto (shortHeightRate M δ coin) atTop (𝓝 0) := by
  have h := Probability.logarithmicBlocks_expected_tendsto_atTop (by positivity : 0 < 2*M) hδ hq
  unfold shortHeightRate
  simpa only [neg_mul, Function.comp_def] using
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)

/-- The finite estimate holds uniformly in all valid degree vectors at every
sufficiently large size; its threshold is the actual real height threshold. -/
theorem eventually_uniformWord_short_height_bound {M β δ : ℝ} (hM : 0 < M)
    (hβ : 0 ≤ β) (hδ : δ ∈ Set.Ioo 0 1) (K : ℕ) (coin : PMF Bool)
    (hcoin : (coin true).toReal ≤ 1-β/(1-δ)-δ*K/(1-δ)) :
    ∀ᶠ n : ℕ in atTop, ∀ (d : Fin n → ℕ) (hd : ValidDegree d),
      (∑ i : Fin n, if K < d i then (d i : ℝ) else 0) ≤ β*n →
      (uniformWordLaw d {w | ((decode d hd w).val.height : ℝ) ≤ M*Real.log (n:ℝ)}).toReal ≤
        shortHeightRate M δ coin n := by
  have hlog : Tendsto (fun n : ℕ => M*Real.log (n:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hM (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hlog.eventually_gt_atTop 1, eventually_ge_atTop 2] with n hnlog hn
  intro d hd hmass
  let ℓ := Probability.logarithmicBlockLength (2*M) n
  let m := Probability.logarithmicBlockCount (2*M) δ n
  have hℓ : 0 < ℓ := Probability.logarithmicBlockLength_pos (by positivity) hn
  have hℓeq : ℓ-1+1 = ℓ := Nat.sub_add_cancel hℓ
  have hceil : 2*M*Real.log (n:ℝ) ≤ (ℓ:ℝ) := Probability.logarithmicBlockLength_ge _ _
  have hgap : M*Real.log (n:ℝ) < ((ℓ-1:ℕ):ℝ) := by
    rw [Nat.cast_sub hℓ, Nat.cast_one]
    linarith
  have hfit : m*ℓ ≤ Nat.floor (δ*(n:ℝ)) := Probability.logarithmicBlocks_fit _ _ _
  have hfloor : (Nat.floor (δ*(n:ℝ)) : ℝ) ≤ δ*(n:ℝ) := Nat.floor_le (mul_nonneg hδ.1.le (Nat.cast_nonneg n))
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hfloorlt : Nat.floor (δ*(n:ℝ)) < n := by
    exact_mod_cast (hfloor.trans_lt (mul_lt_of_lt_one_left hnpos hδ.2))
  have hfitn : m*(ℓ-1+1) ≤ n-1 := by rw [hℓeq]; omega
  have hfitδ : (m:ℝ)*(((ℓ-1:ℕ):ℝ)+1) ≤ δ*n := by
    have hfitreal : (m:ℝ)*(ℓ:ℝ) ≤ Nat.floor (δ*(n:ℝ)) := by exact_mod_cast hfit
    have hcast : ((ℓ-1:ℕ):ℝ)+1 = (ℓ:ℝ) := by exact_mod_cast hℓeq
    rw [hcast]
    exact hfitreal.trans hfloor
  have hfinite := uniformWordLaw_height_lt_le_exp d hd K β δ hβ hδ.1.le hδ.2
    hmass m (ℓ-1) hfitn hfitδ coin hcoin
  have hsubset : {w : WordSpace d | ((decode d hd w).val.height : ℝ) ≤ M*Real.log (n:ℝ)} ⊆
      {w | (decode d hd w).val.height < ℓ-1} := by
    intro w hw
    exact_mod_cast (hw.trans_lt hgap)
  have : Nonempty (WordSpace d) := wordSpace_nonempty d hd
  let : IsProbabilityMeasure (uniformWordLaw d) :=
    Probability.isProbabilityMeasure_uniformOfFinset Finset.univ (Finset.univ_nonempty)
  have hle := ENNReal.toReal_mono (measure_ne_top (uniformWordLaw d) _) (measure_mono hsubset)
  exact hle.trans (by simpa only [hℓeq, shortHeightRate, m, ℓ] using hfinite)

/-- Choose the mass allowance before K, as required by the source argument;
after K, the uniform short-height bound has a rate tending to zero. -/
theorem exists_uniformWord_short_height_rate (M : ℝ) (hM : 0 < M) :
    ∃ β : ℝ, β ∈ Set.Ioo 0 1 ∧ ∀ K : ℕ,
      ∃ rate : ℕ → ℝ, Tendsto rate atTop (𝓝 0) ∧
        ∀ᶠ n : ℕ in atTop, ∀ (d : Fin n → ℕ) (hd : ValidDegree d),
          (∑ i : Fin n, if K < d i then (d i : ℝ) else 0) ≤ β*n →
          (uniformWordLaw d {w | ((decode d hd w).val.height : ℝ) ≤ M*Real.log (n:ℝ)}).toReal ≤
            rate n := by
  let q := Real.exp (-1/(4*(2*M)))
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  obtain ⟨β, hβ, hchoose⟩ := Probability.exists_good_coin_parameters hq0 hq1
  obtain ⟨coin, hcoin⟩ := Probability.exists_coin_of_head_probability hq0.le hq1.le
  refine ⟨β, hβ, ?_⟩
  intro K
  obtain ⟨δ, hδ, hbound⟩ := hchoose K
  refine ⟨shortHeightRate M δ coin, shortHeightRate_tendsto_zero hM hδ.1 coin ?_, ?_⟩
  · rw [hcoin]
  · apply eventually_uniformWord_short_height_bound hM hβ.1.le hδ K coin
    rwa [hcoin]

end CriticalTrees.FoataFuchs
