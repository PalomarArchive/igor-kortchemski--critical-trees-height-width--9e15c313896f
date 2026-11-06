module

public import CriticalTrees.Universal.Subexponential
public import CriticalTrees.Probability.ConditioningBounds

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Subexponential tree-size probabilities

Dwass's factor `n` changes a logarithmic decay rate only by `log n/n`.
Consequently the actual unconditioned Bienaymé size mass has the same
subexponential scale as the bridge endpoint mass. The conditional transfer
lemmas below use the genuine constructed law and its proved finite-tree map.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace CriticalTrees.Universal

/-- Real-valued form of the exact size/bridge probability identity. -/
theorem bridge_toReal_eq_nat_mul_sizeMass (μ : PMF ℕ) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => μ.toMeasure) (countBridges n)).toReal =
      (n : ℝ) * (Law.sizeMass μ n).toReal := by
  rw [bridge_mass_eq_nat_mul_sizeMass, ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-- Admissibility gives genuine positive finite real size probabilities. -/
theorem eventually_sizeMass_toReal_pos (μ : PMF ℕ) :
    ∀ᶠ (n : ℕ) in Law.admissibleAtTop μ, 0 < (Law.sizeMass μ n).toReal := by
  have hadm : ∀ᶠ n in Law.admissibleAtTop μ, Law.Admissible μ n :=
    (eventually_principal.mpr (fun n hn => hn)).filter_mono inf_le_right
  filter_upwards [hadm] with n hn
  exact ENNReal.toReal_pos (ne_of_gt hn) (Law.sizeMass_ne_top μ n)

/-- At an admissible size, the logarithm of the tree-size mass differs from the
bridge logarithm by exactly `log n`. -/
theorem log_sizeMass_eq_log_bridge_sub (μ : PMF ℕ) {n : ℕ}
    (hn : Law.Admissible μ n) :
    Real.log (Law.sizeMass μ n).toReal =
      Real.log (Measure.pi (fun _ : Fin n => μ.toMeasure) (countBridges n)).toReal -
        Real.log (n : ℝ) := by
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Law.admissible_pos hn))
  have hsize : 0 < (Law.sizeMass μ n).toReal :=
    ENNReal.toReal_pos (ne_of_gt hn) (Law.sizeMass_ne_top μ n)
  rw [bridge_toReal_eq_nat_mul_sizeMass, Real.log_mul hnreal hsize.ne']
  linarith

/-- The actual tree-size probability is `exp(-o(n))` along admissible sizes,
with no finite-variance or aperiodicity assumption. -/
theorem tendsto_log_sizeMass_div (μ : PMF ℕ) (hc : Law.IsCritical μ) :
    Tendsto (fun n : ℕ => Real.log (Law.sizeMass μ n).toReal / (n : ℝ))
      (Law.admissibleAtTop μ) (𝓝 0) := by
  have hbridge : Tendsto
      (fun n : ℕ => Real.log
        (Measure.pi (fun _ : Fin n => μ.toMeasure) (countBridges n)).toReal / (n : ℝ))
      (Law.admissibleAtTop μ) (𝓝 0) := by
    simpa only [walkProb_neg_one_eq_bridge_toReal] using tendsto_log_bridge_div μ hc
  have hnat : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ))
      (Law.admissibleAtTop μ) (𝓝 0) := by
    simpa only [Function.comp_def, id_eq] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).mono_left
          (show Law.admissibleAtTop μ ≤ atTop from inf_le_left))
  have hadm : ∀ᶠ n in Law.admissibleAtTop μ, Law.Admissible μ n :=
    (eventually_principal.mpr (fun n hn => hn)).filter_mono inf_le_right
  have heq :
      (fun n : ℕ => Real.log (Law.sizeMass μ n).toReal / (n : ℝ)) =ᶠ[Law.admissibleAtTop μ]
      (fun n : ℕ => Real.log
          (Measure.pi (fun _ : Fin n => μ.toMeasure) (countBridges n)).toReal / (n : ℝ) -
        Real.log (n : ℝ) / (n : ℝ)) := by
    filter_upwards [hadm] with n hn
    rw [log_sizeMass_eq_log_bridge_sub μ hn, sub_div]
  simpa only [sub_zero] using (hbridge.sub hnat).congr' heq.symm

/-- Every fixed exponential is eventually below the genuine tree-size mass on
the same admissible-size filter. -/
theorem eventually_exp_sizeMass_lower (μ : PMF ℕ) (hc : Law.IsCritical μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in Law.admissibleAtTop μ,
      Real.exp (-ε * (n : ℝ)) ≤ (Law.sizeMass μ n).toReal :=
  Probability.eventually_exp_lower_of_log_div_zero inf_le_left
    (eventually_sizeMass_toReal_pos μ) (tendsto_log_sizeMass_div μ hc) hε

/-- The same lower estimate explicitly in the original constructed Bienaymé law. -/
theorem eventually_exp_tree_size_event_lower (μ : PMF ℕ) (hc : Law.IsCritical μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in Law.admissibleAtTop μ,
      Real.exp (-ε * (n : ℝ)) ≤
        (LocallyFinite.bienaymeLaw μ.toMeasure (LocallyFinite.sizeEvent n)).toReal := by
  simpa only [Law.sizeMass_eq_bienayme] using eventually_exp_sizeMass_lower μ hc hε

/-- Actual conditioning on tree size preserves exponential rarity of an
unconditioned measurable-tree event sequence. This is a general transfer lemma,
not an assumption that any particular paper event is exponentially rare. -/
theorem eventually_cond_tree_event_exp (μ : PMF ℕ) (hc : Law.IsCritical μ)
    (A : ℕ → Set LocallyFinite.Tree) {c : ℝ} (hcpos : 0 < c)
    (hrare : ∀ᶠ (n : ℕ) in Law.admissibleAtTop μ,
      (LocallyFinite.bienaymeLaw μ.toMeasure (A n)).toReal ≤ Real.exp (-c * (n : ℝ))) :
    ∀ᶠ (n : ℕ) in Law.admissibleAtTop μ,
      ((LocallyFinite.bienaymeLaw μ.toMeasure)[|LocallyFinite.sizeEvent n] (A n)).toReal ≤
        Real.exp (-(c / 2) * (n : ℝ)) := by
  exact Probability.eventually_cond_toReal_le_exp_half
    (fun _ => LocallyFinite.bienaymeLaw μ.toMeasure) LocallyFinite.sizeEvent A
    LocallyFinite.measurableSet_sizeEvent hcpos hrare
    (fun ε hε => eventually_exp_tree_size_event_lower μ hc hε)

/-- Probabilities of finite-tree events agree under the actual conditioned law
and the public finite law, using the injective finite-tree embedding. -/
theorem sizeLaw_event_eq_cond_image (μ : PMF ℕ) (n : ℕ) (A : Set PlaneTree) :
    Law.sizeLaw μ n A =
      (LocallyFinite.bienaymeLaw μ.toMeasure)[|LocallyFinite.sizeEvent n]
        (PlaneTree.toLocallyFinite '' A) := by
  have hA : MeasurableSet (PlaneTree.toLocallyFinite '' A) :=
    ((Set.to_countable A).image _).measurableSet
  have hpre : PlaneTree.toLocallyFinite ⁻¹' (PlaneTree.toLocallyFinite '' A) = A :=
    Set.preimage_image_eq A PlaneTree.toLocallyFinite_injective
  rw [← Law.map_sizeLaw μ n, Measure.map_apply measurable_from_top hA, hpre]

/-- Exponentially small unconditioned finite-tree events remain exponentially
small under the genuine public size-conditioned law. -/
theorem eventually_sizeLaw_event_exp (μ : PMF ℕ) (hc : Law.IsCritical μ)
    (A : ℕ → Set PlaneTree) {c : ℝ} (hcpos : 0 < c)
    (hrare : ∀ᶠ (n : ℕ) in Law.admissibleAtTop μ,
      (LocallyFinite.bienaymeLaw μ.toMeasure (PlaneTree.toLocallyFinite '' A n)).toReal ≤
        Real.exp (-c * (n : ℝ))) :
    ∀ᶠ (n : ℕ) in Law.admissibleAtTop μ,
      (Law.sizeLaw μ n (A n)).toReal ≤ Real.exp (-(c / 2) * (n : ℝ)) := by
  have h := eventually_cond_tree_event_exp μ hc
    (fun n => PlaneTree.toLocallyFinite '' A n) hcpos hrare
  filter_upwards [h] with n hn
  rwa [← sizeLaw_event_eq_cond_image] at hn

end CriticalTrees.Universal
