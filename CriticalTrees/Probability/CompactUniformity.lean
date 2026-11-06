module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Sequences
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Choose

/-! # Compact uniformity from convergence along all moving sequences -/

@[expose] public section

open Filter
open scoped Topology

namespace CriticalTrees.Probability

/-- Convergence along every escaping time sequence and every convergent sequence
of compact-set arguments implies uniform convergence on that compact set.
No continuity or monotonicity of `F` is assumed. -/
theorem eventually_uniform_abs_lt_of_compact_sequential
    {F : ℝ → ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hseq : ∀ (t v : ℕ → ℝ) (a : ℝ), a ∈ K →
      Tendsto t atTop atTop → (∀ n, v n ∈ K) → Tendsto v atTop (𝓝 a) →
      Tendsto (fun n => F (t n) (v n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ v ∈ K, |F t v| < ε := by
  classical
  by_contra hnot
  simp only [eventually_atTop, not_exists, not_forall, not_lt] at hnot
  choose t ht v hv hbad using fun n : ℕ => hnot (n : ℝ)
  have htlim : Tendsto t atTop atTop :=
    tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  obtain ⟨a, ha, φ, hφ, hvlim⟩ := hK.tendsto_subseq hv
  have hlim := hseq (t ∘ φ) (v ∘ φ) a ha
    (htlim.comp hφ.tendsto_atTop) (fun n => hv (φ n)) hvlim
  have habslim : Tendsto (fun n => |F ((t ∘ φ) n) ((v ∘ φ) n)|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hlim.abs
  obtain ⟨n, hn⟩ := ((tendsto_order.mp habslim).2 ε hε).exists
  exact (not_lt_of_ge (hbad (φ n))) hn

end CriticalTrees.Probability
