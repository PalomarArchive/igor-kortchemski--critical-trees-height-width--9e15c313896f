module

public import CriticalTrees.Universal.Truncation
public import CriticalTrees.Universal.Subexponential
public import CriticalTrees.Probability.IIDConcentration
public import CriticalTrees.Probability.ConditioningBounds
public import CriticalTrees.Law.DegreeMultiset

import Mathlib.Data.Multiset.Filter
import Mathlib.Tactic.Linarith

/-!
# High-degree mass in a critical size-conditioned tree

This proves `lem:nomasshighdegrees` by bounded-offspring Hoeffding concentration
under the original iid law, followed by the proved subexponential bridge lower
bound and the actual degree-multiset law. The exponentially small numerator is
the high-degree event intersected with the bridge event. No exponential upper
tail of the unbounded offspring law is asserted.

The paper's finite-atom binomial decomposition is replaced by one concentration
bound for the bounded aggregate. That alternative argument does not certify
the paper's bypassed intermediate binomial assertions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators

namespace CriticalTrees.Universal

private theorem high_list_sum_cast (K : ℕ) (ds : List ℕ) :
    (((ds.filter (fun k => K < k)).sum : ℕ) : ℝ) =
      (ds.map (fun k => if K < k then (k : ℝ) else 0)).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    by_cases hd : K < d <;> simp [hd, ih, Nat.cast_add]

private theorem iid_high_sum_cast {n : ℕ} (ω : Fin n → ℕ) (K : ℕ) :
    ((((List.ofFn ω).filter (fun k => K < k)).sum : ℕ) : ℝ) =
      ∑ i : Fin n, if K < ω i then (ω i : ℝ) else 0 := by
  rw [high_list_sum_cast, List.map_ofFn, List.sum_ofFn]
  rfl

/-- Bounded aggregate lower deviations are exponentially small under the
original finite iid product law. The cutoff and rate are uniform in `n`. -/
theorem exists_iid_low_truncation_rate (μ : PMF ℕ) (hm : Law.IsCritical μ)
    {β : ℝ} (hβ : 0 < β) :
    ∃ K : ℕ, 0 < K ∧ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      (Measure.pi fun _ : Fin n => μ.toMeasure).real
        {ω | (∑ i : Fin n, boundedOffspring K (ω i)) ≤ (1 - β) * (n : ℝ)} ≤
          Real.exp (-c * (n : ℝ)) := by
  obtain ⟨K, hK, hmean⟩ := exists_positive_cutoff_mean_ge hm hβ
  obtain ⟨c, hc, htail⟩ := Probability.exists_uniform_iid_lower_tail_rate μ
    (boundedOffspring K) 0 (K : ℝ)
    (fun j => ⟨boundedOffspring_nonneg K j, boundedOffspring_le_cutoff K j⟩)
    (half_pos hβ)
  refine ⟨K, hK, c, hc, ?_⟩
  intro n hn
  have hcenter := htail n hn Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hcenter
  apply (measureReal_mono (show
    {ω : Fin n → ℕ | (∑ i : Fin n, boundedOffspring K (ω i)) ≤ (1 - β) * (n : ℝ)} ⊆
    {ω | (∑ i : Fin n, boundedOffspring K (ω i)) - (n : ℝ) *
      (∫ j, boundedOffspring K j ∂μ.toMeasure) ≤ -(β / 2) * (n : ℝ)} from ?_)).trans hcenter
  intro ω hω
  change (∑ i : Fin n, boundedOffspring K (ω i)) ≤ (1 - β) * (n : ℝ) at hω
  change (∑ i : Fin n, boundedOffspring K (ω i)) - (n : ℝ) *
    (∫ j : ℕ, boundedOffspring K j ∂μ.toMeasure) ≤ -(β / 2) * (n : ℝ)
  have hmul := mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  nlinarith

/-- Under endpoint bridge conditioning, high total degree forces a downward
fluctuation of the bounded aggregate. The intersection, not the unconditional
high-degree event, is exponentially small. -/
theorem exists_iid_bridge_high_degree_rate (μ : PMF ℕ) (hm : Law.IsCritical μ)
    {β : ℝ} (hβ : 0 < β) :
    ∃ K : ℕ, 0 < K ∧ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      (Measure.pi fun _ : Fin n => μ.toMeasure).real
        (countBridges n ∩ {ω | β * (n : ℝ) <
          ((((List.ofFn ω).filter (fun k => K < k)).sum : ℕ) : ℝ)}) ≤
          Real.exp (-c * (n : ℝ)) := by
  obtain ⟨K, hK, c, hc, hlow⟩ := exists_iid_low_truncation_rate μ hm hβ
  refine ⟨K, hK, c, hc, ?_⟩
  intro n hn
  apply (measureReal_mono (show
    countBridges n ∩ {ω : Fin n → ℕ | β * (n : ℝ) <
      ((((List.ofFn ω).filter (fun k => K < k)).sum : ℕ) : ℝ)} ⊆
    {ω | (∑ i : Fin n, boundedOffspring K (ω i)) ≤ (1 - β) * (n : ℝ)} from ?_)).trans
    (hlow n hn)
  intro ω hω
  have hbNat : (∑ i : Fin n, ω i) + 1 = n := hω.1
  have hb : (∑ i : Fin n, (ω i : ℝ)) + 1 = (n : ℝ) := by exact_mod_cast hbNat
  have hsplit := sum_boundedOffspring_add_high Finset.univ ω K
  have hhigh := hω.2
  change β * (n : ℝ) <
    ((((List.ofFn ω).filter (fun k => K < k)).sum : ℕ) : ℝ) at hhigh
  rw [iid_high_sum_cast] at hhigh
  change (∑ i : Fin n, boundedOffspring K (ω i)) ≤ (1 - β) * (n : ℝ)
  nlinarith

private theorem high_degree_bad_law (μ : PMF ℕ) (n K : ℕ) (β : ℝ) :
    (Law.sizeLaw μ n {t : PlaneTree | β * (n : ℝ) <
      (((t.degrees.filter (fun k => K < k)).sum : ℕ) : ℝ)}).toReal =
    ((Measure.pi fun _ : Fin n => μ.toMeasure)[|countBridges n]
      {ω | β * (n : ℝ) <
        ((((List.ofFn ω).filter (fun k => K < k)).sum : ℕ) : ℝ)}).toReal := by
  have h := Law.degree_multiset_law μ n
    {s : Multiset ℕ | β * (n : ℝ) < (((s.filter (fun k => K < k)).sum : ℕ) : ℝ)}
  simpa only [Set.mem_ofPred_eq, Multiset.filter_coe, Multiset.sum_coe] using
    congrArg ENNReal.toReal h

/-- One positive cutoff makes high-degree total mass negligible along the exact
admissible-size filter. The cutoff is independent of the final probability error. -/
theorem exists_high_degree_mass_tendsto_zero (μ : PMF ℕ) (hm : Law.IsCritical μ)
    {β : ℝ} (hβ : 0 < β) :
    ∃ K : ℕ, 0 < K ∧ Tendsto
      (fun n : ℕ => (Law.sizeLaw μ n {t : PlaneTree | β * (n : ℝ) <
        (((t.degrees.filter (fun k => K < k)).sum : ℕ) : ℝ)}).toReal)
      (Law.admissibleAtTop μ) (𝓝 0) := by
  obtain ⟨K, hK, c, hc, hnum⟩ := exists_iid_bridge_high_degree_rate μ hm hβ
  let a (n : ℕ) : ℝ := (Measure.pi fun _ : Fin n => μ.toMeasure).real
    (countBridges n ∩ {ω | β * (n : ℝ) <
      ((((List.ofFn ω).filter (fun k => K < k)).sum : ℕ) : ℝ)})
  let b (n : ℕ) : ℝ :=
    (Measure.pi (fun _ : Fin n => μ.toMeasure) (countBridges n)).toReal
  have ha : ∀ᶠ (n : ℕ) in Law.admissibleAtTop μ, a n ≤ Real.exp (-c * (n : ℝ)) := by
    filter_upwards [(eventually_ge_atTop 1).filter_mono
      (show Law.admissibleAtTop μ ≤ atTop from inf_le_left)] with n hn
    exact hnum n hn
  have hb : ∀ η : ℝ, 0 < η → ∀ᶠ (n : ℕ) in Law.admissibleAtTop μ,
      Real.exp (-η * (n : ℝ)) ≤ b n := by
    intro η hη
    simpa only [b, walkProb_neg_one_eq_bridge_toReal] using eventually_exp_bridge_lower μ hm hη
  have hratio := Probability.tendsto_div_zero_of_exp_subexponential
    (show Law.admissibleAtTop μ ≤ atTop from inf_le_left) hc
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ha hb
  refine ⟨K, hK, hratio.congr' ?_⟩
  apply Eventually.of_forall
  intro n
  symm
  dsimp only
  rw [high_degree_bad_law]
  exact Probability.cond_toReal_eq_div
    (Measure.pi fun _ : Fin n => μ.toMeasure) (countBridges n)
    {ω | β * (n : ℝ) < ((((List.ofFn ω).filter (fun k => K < k)).sum : ℕ) : ℝ)}
    (Set.to_countable _).measurableSet

/-- Source `lem:nomasshighdegrees`, with its exact positive-cutoff and probability
quantifiers and limits restricted to the paper's admissible sizes. -/
theorem no_mass_high_degrees (μ : PMF ℕ) (hm : Law.IsCritical μ) (β ε : ℝ)
    (hβ : β ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ n : ℕ in Law.admissibleAtTop μ,
      1 - ε < (Law.sizeLaw μ n
        {t : PlaneTree | (((t.degrees.filter (fun k => K < k)).sum : ℕ) : ℝ) ≤
          β * (n : ℝ)}).toReal := by
  obtain ⟨K, hK, hbad⟩ := exists_high_degree_mass_tendsto_zero μ hm hβ.1
  have hev := hbad.eventually (Iio_mem_nhds hε.1)
  have hadm : ∀ᶠ n in Law.admissibleAtTop μ, Law.Admissible μ n :=
    (eventually_principal.mpr (fun n hn => hn)).filter_mono inf_le_right
  refine ⟨K, hK, ?_⟩
  filter_upwards [hev, hadm] with n hn ha
  let : IsProbabilityMeasure (Law.sizeLaw μ n) := Law.isProbabilityMeasure_sizeLaw μ ha
  have hset : {t : PlaneTree | (((t.degrees.filter (fun k => K < k)).sum : ℕ) : ℝ) ≤
      β * (n : ℝ)} =
      {t : PlaneTree | β * (n : ℝ) <
        (((t.degrees.filter (fun k => K < k)).sum : ℕ) : ℝ)}ᶜ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
  rw [hset]
  change 1 - ε < (Law.sizeLaw μ n).real
    {t : PlaneTree | β * (n : ℝ) <
      (((t.degrees.filter (fun k => K < k)).sum : ℕ) : ℝ)}ᶜ
  rw [probReal_compl_eq_one_sub (Set.to_countable _).measurableSet]
  change (Law.sizeLaw μ n).real
    {t : PlaneTree | β * (n : ℝ) <
      (((t.degrees.filter (fun k => K < k)).sum : ℕ) : ℝ)} < ε at hn
  linarith

end CriticalTrees.Universal
