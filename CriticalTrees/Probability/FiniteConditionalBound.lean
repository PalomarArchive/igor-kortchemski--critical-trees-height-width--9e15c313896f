module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Data.Set.Pairwise.Basic

/-! # A finite conditional bound with an exceptional observation event -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace CriticalTrees.Probability

/-- If a conditional event bound holds on every positive-mass observation
fiber satisfying `P`, then the unconditional event is bounded by the mass of
the exceptional observations plus the conditional bound. The observation type
itself need not be finite: a finite sample space has finite image. -/
theorem measure_le_bad_add_of_conditional_bound
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → β) (P : β → Prop)
    (A : Set Ω) (c : ℝ≥0∞)
    (hcond : ∀ b, P b → 0 < μ {ω | f ω = b} →
      (ProbabilityTheory.cond μ {ω | f ω = b}) A ≤ c) :
    μ A ≤ μ {ω | ¬ P (f ω)} + c := by
  classical
  let R := {b : β // b ∈ Set.range f}
  let X : Ω → R := fun ω => ⟨f ω, ⟨ω, rfl⟩⟩
  have hXsurj : Function.Surjective X := by
    rintro ⟨b, ⟨ω, rfl⟩⟩
    exact ⟨ω, rfl⟩
  let : Finite R := Finite.of_surjective X hXsurj
  let : Fintype R := Fintype.ofFinite R
  let : MeasurableSpace R := ⊤
  have hX : Measurable X := measurable_of_finite X
  let fiber : R → Set Ω := fun x => X ⁻¹' {x}
  let good : Finset R := Finset.univ.filter (fun x => P x.val)
  let bad : Finset R := Finset.univ.filter (fun x => ¬ P x.val)
  let goodEvent : Set Ω := {ω | P (f ω)}
  let badEvent : Set Ω := {ω | ¬ P (f ω)}
  let mass : R → ℝ≥0∞ := fun x => μ (fiber x)
  let condMass : R → ℝ≥0∞ := fun x => (ProbabilityTheory.cond μ (fiber x)) A
  let term : R → ℝ≥0∞ := fun x => mass x * condMass x
  have hfiber_meas (x : R) : MeasurableSet (fiber x) := hX (measurableSet_singleton x)
  have hfiber_eq (x : R) : fiber x = {ω | f ω = x.val} := by
    ext ω
    change X ω = x ↔ f ω = x.val
    constructor
    · intro h
      exact congrArg Subtype.val h
    · intro h
      exact Subtype.ext h
  have hdecomp := ProbabilityTheory.sum_meas_smul_cond_fiber hX μ
  have hmass : μ A = ∑ x : R, term x := by
    have hEval := congrArg (fun ν : Measure Ω => ν A) hdecomp
    simpa only [Measure.coe_finsetSum, Measure.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, term, mass, condMass, fiber] using hEval.symm
  have hgoodUnion : goodEvent = ⋃ x ∈ good, fiber x := by
    ext ω
    simp [goodEvent, good, fiber, X]
  have hbadUnion : badEvent = ⋃ x ∈ bad, fiber x := by
    ext ω
    simp [badEvent, bad, fiber, X]
  have hgoodDisjoint : Set.PairwiseDisjoint (↑good) fiber := by
    intro x hx y hy hxy
    apply Set.disjoint_left.mpr
    intro ω hxω hyω
    apply hxy
    have hxEq : X ω = x := by change X ω = x at hxω; exact hxω
    have hyEq : X ω = y := by change X ω = y at hyω; exact hyω
    exact hxEq.symm.trans hyEq
  have hbadDisjoint : Set.PairwiseDisjoint (↑bad) fiber := by
    intro x hx y hy hxy
    apply Set.disjoint_left.mpr
    intro ω hxω hyω
    apply hxy
    have hxEq : X ω = x := by change X ω = x at hxω; exact hxω
    have hyEq : X ω = y := by change X ω = y at hyω; exact hyω
    exact hxEq.symm.trans hyEq
  have hgoodMass : (∑ x ∈ good, mass x) = μ goodEvent := by
    calc
      (∑ x ∈ good, mass x) = μ (⋃ x ∈ good, fiber x) :=
        (measure_biUnion_finset hgoodDisjoint (fun x _ => hfiber_meas x)).symm
      _ = μ goodEvent := congrArg (fun s : Set Ω => μ s) hgoodUnion.symm
  have hbadMass : (∑ x ∈ bad, mass x) = μ badEvent := by
    calc
      (∑ x ∈ bad, mass x) = μ (⋃ x ∈ bad, fiber x) :=
        (measure_biUnion_finset hbadDisjoint (fun x _ => hfiber_meas x)).symm
      _ = μ badEvent := congrArg (fun s : Set Ω => μ s) hbadUnion.symm
  have hgoodMass_le : (∑ x ∈ good, mass x) ≤ 1 := by
    calc
      (∑ x ∈ good, mass x) = μ goodEvent := hgoodMass
      _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hgoodTerms : (∑ x ∈ good, term x) ≤ c * (∑ x ∈ good, mass x) := by
    calc
      (∑ x ∈ good, term x) ≤ ∑ x ∈ good, c * mass x := by
        apply Finset.sum_le_sum
        intro x hx
        dsimp [term, mass, condMass]
        by_cases hm : μ (fiber x) = 0
        · simp [hm]
        · have hpos : 0 < μ (fiber x) := lt_of_le_of_ne bot_le (Ne.symm hm)
          have hxP : P x.val := (Finset.mem_filter.mp hx).2
          have hpos' : 0 < μ {ω | f ω = x.val} := by
            rw [← hfiber_eq x]
            exact hpos
          have hbound := hcond x.val hxP hpos'
          have hbound' : (ProbabilityTheory.cond μ (fiber x)) A ≤ c := by
            rw [hfiber_eq x]
            exact hbound
          calc
            μ (fiber x) * (ProbabilityTheory.cond μ (fiber x)) A ≤
                μ (fiber x) * c := mul_le_mul_right hbound' _
            _ = c * μ (fiber x) := mul_comm _ _
      _ = c * (∑ x ∈ good, mass x) := by
        simp only [Finset.mul_sum]
  have hbadTerms : (∑ x ∈ bad, term x) ≤ μ badEvent := by
    calc
      (∑ x ∈ bad, term x) ≤ ∑ x ∈ bad, mass x := by
        apply Finset.sum_le_sum
        intro x hx
        dsimp [term, mass, condMass]
        have hcond_le : (ProbabilityTheory.cond μ (fiber x)) A ≤ 1 := by
          exact MeasureTheory.prob_le_one
        calc
          μ (fiber x) * (ProbabilityTheory.cond μ (fiber x)) A ≤
              μ (fiber x) * 1 := mul_le_mul_right hcond_le _
          _ = μ (fiber x) := by simp
      _ = μ badEvent := hbadMass
  have hsplit : (∑ x : R, term x) =
      (∑ x ∈ good, term x) + (∑ x ∈ bad, term x) := by
    simpa [good, bad, term] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : R => P x.val) term).symm
  calc
    μ A = ∑ x : R, term x := hmass
    _ = (∑ x ∈ good, term x) + (∑ x ∈ bad, term x) := hsplit
    _ ≤ c * (∑ x ∈ good, mass x) + μ badEvent := add_le_add hgoodTerms hbadTerms
    _ ≤ c * 1 + μ badEvent :=
      add_le_add (mul_le_mul_right hgoodMass_le c) le_rfl
    _ = c + μ badEvent := by simp
    _ = μ badEvent + c := add_comm _ _

end CriticalTrees.Probability
