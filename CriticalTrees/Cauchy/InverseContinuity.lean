module

public import CriticalTrees.Cauchy.InverseScale
public import Mathlib.Topology.Order.MonotoneContinuity

/-! # Continuity of the actual inverse survival scale

The proved range and inverse identities produce an order isomorphism. Its
continuity applies to the actual restricted-domain inverse, rather than an
assumed continuous version of `Function.invFun`.
-/

@[expose] public section

namespace CriticalTrees.Cauchy

/-- The survival integral is an order isomorphism after reversing its domain. -/
noncomputable def survivalScaleOrderIso (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (hne : μ 1 ≠ 1) : (Set.Ioc (0 : ℝ) 1)ᵒᵈ ≃o Set.Ici (0 : ℝ) where
  toFun s := ⟨survivalScale μ s.val, survivalScale_nonneg μ hm hne s.property⟩
  invFun y := ⟨inverseSurvivalScale μ y.val, inverseSurvivalScale_mem μ y.val⟩
  left_inv s := Subtype.ext (inverse_survivalScale μ hm hne s.property)
  right_inv y := Subtype.ext (survivalScale_inverse μ hm hne y.property)
  map_rel_iff' := by
    intro s t
    change survivalScale μ s.val ≤ survivalScale μ t.val ↔ t.val ≤ s.val
    constructor
    · intro h
      by_contra hnot
      have hlt := strictAntiOn_survivalScale μ hm hne s.property t.property
        (lt_of_not_ge hnot)
      exact (not_le_of_gt hlt) h
    · intro h
      exact (strictAntiOn_survivalScale μ hm hne).antitoneOn t.property s.property h

/-- The actual inverse scale is continuous everywhere on its nonnegative range,
including the endpoint zero. -/
theorem continuousOn_inverseSurvivalScale (μ : PMF ℕ) (hm : Law.IsCritical μ)
    (hne : μ 1 ≠ 1) : ContinuousOn (inverseSurvivalScale μ) (Set.Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp
    (continuous_ofDual.comp (survivalScaleOrderIso μ hm hne).symm.continuous)

end CriticalTrees.Cauchy
