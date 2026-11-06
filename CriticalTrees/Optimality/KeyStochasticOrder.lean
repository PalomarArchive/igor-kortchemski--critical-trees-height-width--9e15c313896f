module

public import CriticalTrees.Optimality.StochasticOrderDefs
public import CriticalTrees.Optimality.StochasticOrder

/-! # Key statement: source `thm:stochastic_order` (AD22, Theorem 9)

Frozen key statement for source lines 1285–1290, sealed on 6 November 2026 by
the provider theorem `stochastic_order_height` (reviews in docs/source-reviews/).
-/

@[expose] public section

namespace CriticalTrees.Optimality

/-- Source `thm:stochastic_order`: if `d ≺ d'` then the height of a uniform
labelled tree with degree sequence `d` is stochastically dominated by that for
`d'`, i.e. `P(H(T_d) ≤ t) ≥ P(H(T_{d'}) ≤ t)` for every real `t`. Here `d` is a
degree sequence of a tree on `n ≥ 1` vertices; the order preserves the sum. -/
theorem key_thm_stochastic_order {n : ℕ} (hn : 0 < n) (d d' : Fin n → ℕ)
    (hd : ∑ i, d i = n - 1) (hdd' : SkewPrecedes d d') (t : ℝ) :
    degreeHeightCDF d' t ≤ degreeHeightCDF d t := by
  exact stochastic_order_height hn d d' hd hdd' t

end CriticalTrees.Optimality
