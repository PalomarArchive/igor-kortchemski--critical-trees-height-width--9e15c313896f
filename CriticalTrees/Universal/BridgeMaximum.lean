module

public import CriticalTrees.Universal.Subexponential
public import CriticalTrees.Universal.Truncation
public import CriticalTrees.Probability.IIDConcentration
public import CriticalTrees.Walk.FinitePrefix
public import CriticalTrees.Probability.ConditioningBounds
public import CriticalTrees.Probability.ExponentialAbsorption

/-!
# Critical bridge maximum displacement

Both positive and negative prefix deviations on an endpoint bridge force a
lower deviation of bounded offspring sums, respectively on the complementary
coordinates or on the prefix coordinates. This retains the endpoint
intersection, which is essential for laws with heavy upper tails.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators
namespace CriticalTrees.Universal

/-- The source maximum event, expressed by its finitely many prefix values.
The initial zero and terminal value are both included. -/
def bridgeMaximumEvent (n : ℕ) (ε : ℝ) : Set (Fin n → ℕ) :=
  {ω | ∃ m : ℕ, m ≤ n ∧ ε * n ≤ |((((stepWord ω).take m).sum : ℤ) : ℝ)|}

/-- A lower-tail event for a bounded offspring sum on any coordinate set. -/
def boundedLowerEvent (μ : PMF ℕ) (K : ℕ) (η : ℝ) (n : ℕ)
    (I : Finset (Fin n)) : Set (Fin n → ℕ) :=
  {ω | (∑ i ∈ I, boundedOffspring K (ω i)) -
    (I.card : ℝ) * (∫ j, boundedOffspring K j ∂μ.toMeasure) ≤ -η * n}

private theorem card_mul_mean_lower {n : ℕ} (I : Finset (Fin n))
    {ε a : ℝ} (hε : 0 < ε) (ha : 1 - ε / 2 ≤ a) :
    (I.card : ℝ) - (ε / 2) * n ≤ (I.card : ℝ) * a := by
  have hcard : (I.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show I.card ≤ n by simpa using Finset.card_le_univ I)
  have hmul := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg I.card)
  have hsize := mul_le_mul_of_nonneg_left hcard (show 0 ≤ ε / 2 by linarith)
  nlinarith

/-- On the bridge, a large absolute prefix forces a lower-tail event on the
prefix or on its complement. No independence is assumed in this deterministic
inclusion. -/
theorem bridge_prefix_lower_event (μ : PMF ℕ) {ε : ℝ} (hε : 0 < ε)
    (K : ℕ) (hmean : 1 - ε / 2 ≤ ∫ j, boundedOffspring K j ∂μ.toMeasure)
    {n : ℕ} {ω : Fin n → ℕ} (hb : ω ∈ countBridges n) (m : ℕ)
    (hlarge : ε * n ≤ |((((stepWord ω).take m).sum : ℤ) : ℝ)|) :
    ω ∈ boundedLowerEvent μ K (ε / 2) n (Walk.prefixIndices n m) ∨
      ω ∈ boundedLowerEvent μ K (ε / 2) n (Walk.prefixIndices n m)ᶜ := by
  let I := Walk.prefixIndices n m
  have hsumI : (∑ i ∈ I, boundedOffspring K (ω i)) ≤ ∑ i ∈ I, (ω i : ℝ) :=
    Finset.sum_le_sum (fun i _ => boundedOffspring_le K (ω i))
  have hsumJ : (∑ i ∈ Iᶜ, boundedOffspring K (ω i)) ≤ ∑ i ∈ Iᶜ, (ω i : ℝ) :=
    Finset.sum_le_sum (fun i _ => boundedOffspring_le K (ω i))
  have hmeanI := card_mul_mean_lower I hε hmean
  have hmeanJ := card_mul_mean_lower Iᶜ hε hmean
  have hwalk := Walk.sum_take_stepWord_real ω m
  change ((((stepWord ω).take m).sum : ℤ) : ℝ) =
    (∑ i ∈ I, (ω i : ℝ)) - I.card at hwalk
  have htotal : (∑ i ∈ I, (ω i : ℝ)) + (∑ i ∈ Iᶜ, (ω i : ℝ)) = (n : ℝ) - 1 := by
    rw [Finset.sum_add_sum_compl]
    exact Walk.sum_offspring_real_of_bridge hb
  have hcards : (I.card : ℝ) + (Iᶜ.card : ℝ) = (n : ℝ) := by
    exact_mod_cast (show I.card + Iᶜ.card = n by simp)
  rcases le_abs.mp hlarge with hpos | hneg
  · right
    change (∑ i ∈ Iᶜ, boundedOffspring K (ω i)) -
      (Iᶜ.card : ℝ) * (∫ j, boundedOffspring K j ∂μ.toMeasure) ≤ -(ε / 2) * n
    linarith
  · left
    change (∑ i ∈ I, boundedOffspring K (ω i)) -
      (I.card : ℝ) * (∫ j, boundedOffspring K j ∂μ.toMeasure) ≤ -(ε / 2) * n
    linarith

/-- A finite union of bounded lower-tail events controls the entire maximum
event on the bridge. The estimate is on the intersection with the bridge,
not on the unconditioned heavy-tailed maximum. -/
theorem bridge_maximum_inter_bound (μ : PMF ℕ) {ε : ℝ} (hε : 0 < ε)
    (K : ℕ) (hmean : 1 - ε / 2 ≤ ∫ j, boundedOffspring K j ∂μ.toMeasure)
    {n : ℕ} (hn : 1 ≤ n) :
    (Measure.pi fun _ : Fin n => μ.toMeasure).real
      (countBridges n ∩ bridgeMaximumEvent n ε) ≤
      2 * ((n : ℝ) + 1) *
        Real.exp (-((ε / 2) ^ 2 / (2 * (Probability.concentrationProxy 0 K : ℝ))) * n) := by
  let P := Measure.pi fun _ : Fin n => μ.toMeasure
  let E : Fin (n + 1) → Set (Fin n → ℕ) := fun m =>
    boundedLowerEvent μ K (ε / 2) n (Walk.prefixIndices n m.val) ∪
      boundedLowerEvent μ K (ε / 2) n (Walk.prefixIndices n m.val)ᶜ
  let R := Real.exp (-((ε / 2) ^ 2 / (2 * (Probability.concentrationProxy 0 K : ℝ))) * n)
  have hsubset : countBridges n ∩ bridgeMaximumEvent n ε ⊆ ⋃ m, E m := by
    rintro ω ⟨hb, m, hm, hlarge⟩
    exact Set.mem_iUnion.mpr ⟨⟨m, by omega⟩,
      bridge_prefix_lower_event μ hε K hmean hb m hlarge⟩
  have hbound (I : Finset (Fin n)) : P.real (boundedLowerEvent μ K (ε / 2) n I) ≤ R := by
    exact Probability.iid_subset_lower_tail_uniform μ (boundedOffspring K) 0 K
      (fun j => ⟨boundedOffspring_nonneg K j, boundedOffspring_le_cutoff K j⟩)
      (show 0 < ε / 2 by linarith) n hn I
  calc
    P.real (countBridges n ∩ bridgeMaximumEvent n ε) ≤ P.real (⋃ m, E m) :=
      measureReal_mono hsubset
    _ ≤ ∑ m, P.real (E m) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _m : Fin (n + 1), (R + R) := by
      apply Finset.sum_le_sum
      intro m _
      exact (measureReal_union_le _ _).trans (add_le_add (hbound _) (hbound _))
    _ = 2 * ((n : ℝ) + 1) * R := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      ring

/-- Source `prop:width_bound`: the maximum absolute displacement of the
critical iid bridge is exponentially unlikely at any fixed linear threshold.
The original offspring law may have infinite variance or periodic support. -/
theorem exists_exp_cond_bridge_maximum (μ : PMF ℕ) (hc : Law.IsCritical μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ((Measure.pi fun _ : Fin n => μ.toMeasure)[|countBridges n]
        (bridgeMaximumEvent n ε)).toReal ≤ Real.exp (-δ * n) := by
  obtain ⟨K, _hK, hmean⟩ := exists_positive_cutoff_mean_ge hc hε
  let c := (ε / 2) ^ 2 / (2 * (Probability.concentrationProxy 0 K : ℝ))
  have hcpos : 0 < c := div_pos (sq_pos_of_pos (half_pos hε))
    (mul_pos zero_lt_two (Probability.concentrationProxy_pos 0 K))
  obtain ⟨N₁, hN₁⟩ :=
    (Probability.eventually_two_mul_succ_exp_le_half hcpos).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := exists_exp_iid_bridge_lower μ hc
    (show 0 < c / 4 by positivity)
  refine ⟨c / 4, by positivity, max (max N₁ N₂) 1, ?_⟩
  intro n hn
  have hn₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ _).trans hn)
  have hn₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ _).trans hn)
  have hnpos : 1 ≤ n := (le_max_right _ _).trans hn
  let P := Measure.pi fun _ : Fin n => μ.toMeasure
  by_cases hzero : P (countBridges n) = 0
  · rw [cond_eq_zero_of_meas_eq_zero hzero]
    simpa only [Measure.coe_zero, Pi.zero_apply, ENNReal.toReal_zero] using
      (Real.exp_pos (-(c / 4) * (n : ℝ))).le
  have hraw : P.real (countBridges n ∩ bridgeMaximumEvent n ε) ≤
      Real.exp (-(c / 2) * n) :=
    (bridge_maximum_inter_bound μ hε K hmean hnpos).trans (hN₁ n hn₁)
  have hden : Real.exp (-(c / 4) * n) ≤ (P (countBridges n)).toReal :=
    hN₂ n hn₂ hzero
  rw [Probability.cond_toReal_eq_div P (countBridges n) (bridgeMaximumEvent n ε)
    ((Set.to_countable _).measurableSet)]
  have hratio := Probability.div_le_exp_sub hraw hden
  have heq : c / 2 - c / 4 = c / 4 := by ring
  simpa only [heq, Measure.real_def] using hratio

end CriticalTrees.Universal
