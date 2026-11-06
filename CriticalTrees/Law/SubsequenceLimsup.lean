module

public import CriticalTrees.Law.SizeSupport
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Order.Filter.AtTopBot.Tendsto

/-! # A probability-one admissible subsequence gives the full admissible limsup -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace CriticalTrees.Law

theorem sizeLaw_limsup_eq_one_of_subsequence (μ : PMF ℕ) (A : ℕ → Set PlaneTree)
    (n : ℕ → ℕ) (hn : StrictMono n) (hadm : ∀ i, Admissible μ (n i))
    (hlim : Tendsto (fun i => (sizeLaw μ (n i) (A (n i))).toReal) atTop (𝓝 1)) :
    Filter.limsup (fun k => (sizeLaw μ k (A k)).toReal) (admissibleAtTop μ) = 1 := by
  have ht : Tendsto n atTop (admissibleAtTop μ) := by
    apply tendsto_inf.2
    exact ⟨hn.tendsto_atTop, tendsto_principal.2 (Eventually.of_forall hadm)⟩
  let : (admissibleAtTop μ).NeBot := ht.neBot
  have hupper (k : ℕ) : (sizeLaw μ k (A k)).toReal ≤ 1 := sizeLaw_real_le_one μ k (A k)
  apply le_antisymm
  · exact limsup_le_of_le (isCoboundedUnder_le_of_le (admissibleAtTop μ)
      (fun _ => ENNReal.toReal_nonneg)) (Eventually.of_forall hupper)
  · apply le_limsup_of_le (isBoundedUnder_of ⟨1, hupper⟩)
    intro b hb
    exact le_of_tendsto hlim (ht.eventually hb)

end CriticalTrees.Law
