module

public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! # A genuine one-step thinning coupling

The head part is a submeasure of the original law restricted to the good event.
The remaining measure is paired with tails. This supplies a one-step joint
law; independence over multiple steps requires a separate construction.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CriticalTrees.Probability

variable {α : Type*} [MeasurableSpace α]

noncomputable def headSubmeasure (μ : Measure α) (A : Set α) (p : ℝ≥0∞) : Measure α :=
  (p / μ A) • μ.restrict A

theorem headSubmeasure_le (μ : Measure α) (A : Set α) (p : ℝ≥0∞)
    (hp : p ≤ μ A) : headSubmeasure μ A p ≤ μ := by
  have hfactor : p / μ A ≤ 1 := ENNReal.div_le_of_le_mul (by simpa using hp)
  apply Measure.le_iff.mpr
  intro s hs
  rw [headSubmeasure, Measure.smul_apply, smul_eq_mul]
  calc
    p / μ A * μ.restrict A s ≤ 1 * μ.restrict A s := mul_le_mul hfactor le_rfl bot_le bot_le
    _ ≤ μ s := by simpa only [one_mul] using Measure.restrict_le_self (μ := μ) (s := A) s

theorem headSubmeasure_univ (μ : Measure α) [IsFiniteMeasure μ]
    (A : Set α) (p : ℝ≥0∞) (hp : p ≤ μ A) :
    headSubmeasure μ A p Set.univ = p := by
  rw [headSubmeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply
    MeasurableSet.univ, Set.univ_inter]
  exact ENNReal.div_mul_cancel' (fun h => le_antisymm (h ▸ hp) bot_le)
    (fun h => (measure_ne_top μ A h).elim)

theorem headSubmeasure_compl (μ : Measure α) (A : Set α) (hA : MeasurableSet A)
    (p : ℝ≥0∞) : headSubmeasure μ A p Aᶜ = 0 := by
  simp [headSubmeasure, Measure.restrict_apply hA.compl]

noncomputable def thinningJoint (μ : Measure α) (A : Set α) (p : ℝ≥0∞) :
    Measure (α × Bool) :=
  Measure.map (fun x => (x, true)) (headSubmeasure μ A p) +
    Measure.map (fun x => (x, false)) (μ - headSubmeasure μ A p)

theorem thinningJoint_fst (μ : Measure α) [IsFiniteMeasure μ]
    (A : Set α) (p : ℝ≥0∞) (hp : p ≤ μ A) :
    Measure.map Prod.fst (thinningJoint μ A p) = μ := by
  have hle := headSubmeasure_le μ A p hp
  have : IsFiniteMeasure (headSubmeasure μ A p) := isFiniteMeasure_of_le μ hle
  have ht : Measurable (fun x : α => (x, true)) := measurable_id.prodMk measurable_const
  have hf : Measurable (fun x : α => (x, false)) := measurable_id.prodMk measurable_const
  rw [thinningJoint, Measure.map_add _ _ measurable_fst,
    Measure.map_map measurable_fst ht, Measure.map_map measurable_fst hf]
  change Measure.map id (headSubmeasure μ A p) +
    Measure.map id (μ - headSubmeasure μ A p) = μ
  rw [Measure.map_id, Measure.map_id]
  rw [add_comm, Measure.sub_add_cancel_of_le hle]

theorem thinningJoint_isProbability (μ : Measure α) [IsProbabilityMeasure μ]
    (A : Set α) (p : ℝ≥0∞) (hp : p ≤ μ A) :
    IsProbabilityMeasure (thinningJoint μ A p) := by
  constructor
  have h := congrArg (fun ν : Measure α => ν Set.univ) (thinningJoint_fst μ A p hp)
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h
  exact h.trans (measure_univ : μ Set.univ = 1)

theorem thinningJoint_head_mass (μ : Measure α) [IsFiniteMeasure μ]
    (A : Set α) (p : ℝ≥0∞) (hp : p ≤ μ A) :
    thinningJoint μ A p {z | z.2 = true} = p := by
  have ht : Measurable (fun x : α => (x, true)) := measurable_id.prodMk measurable_const
  have hf : Measurable (fun x : α => (x, false)) := measurable_id.prodMk measurable_const
  have hs : MeasurableSet {z : α × Bool | z.2 = true} :=
    measurable_snd (measurableSet_singleton true)
  rw [thinningJoint, Measure.add_apply, Measure.map_apply ht hs, Measure.map_apply hf hs]
  simp only [Set.preimage_ofPred_eq, Set.ofPred_true, Bool.false_eq_true, Set.ofPred_false,
    measure_empty, add_zero]
  exact headSubmeasure_univ μ A p hp

theorem thinningJoint_head_good (μ : Measure α) (A : Set α) (hA : MeasurableSet A)
    (p : ℝ≥0∞) :
    ∀ᵐ z ∂thinningJoint μ A p, z.2 = true → z.1 ∈ A := by
  have ht : Measurable (fun x : α => (x, true)) := measurable_id.prodMk measurable_const
  have hf : Measurable (fun x : α => (x, false)) := measurable_id.prodMk measurable_const
  rw [ae_iff]
  have hs : MeasurableSet {z : α × Bool | ¬ (z.2 = true → z.1 ∈ A)} := by
    have heq : {z : α × Bool | ¬ (z.2 = true → z.1 ∈ A)} =
        {z : α × Bool | z.2 = true} ∩ Prod.fst ⁻¹' Aᶜ := by ext z; simp
    rw [heq]
    exact (measurable_snd (measurableSet_singleton true)).inter
      (measurable_fst hA.compl)
  rw [thinningJoint, Measure.add_apply, Measure.map_apply ht hs, Measure.map_apply hf hs]
  simp only [Set.preimage_ofPred_eq, true_implies, Bool.false_eq_true, false_implies,
    not_true_eq_false, Set.ofPred_false, measure_empty, add_zero]
  exact headSubmeasure_compl μ A hA p

end CriticalTrees.Probability
