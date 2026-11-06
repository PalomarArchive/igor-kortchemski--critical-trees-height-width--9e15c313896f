module

public import CriticalTrees.Tree.FoataFuchs.SamplingCoupling
public import CriticalTrees.Tree.FoataFuchs.Height
public import CriticalTrees.Tree.FoataFuchs.DecodeConstruction
public import CriticalTrees.Probability.CoinBlocks

/-! # A finite short-height bound from the genuine iid coupling -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

/-- An all-head block of L+1 entries supplies L genuine downward edges. -/
theorem height_le_of_coupled_allHeads (d : Fin n → ℕ) (hd : ValidDegree d)
    (K m L : ℕ) (hfit : m * (L+1) ≤ n-1) (w : WordSpace d)
    (b : Fin (m * (L+1)) → Bool)
    (hgood : ∀ j : Fin (m * (L+1)), b j = true →
      GoodPosition d K w ⟨j.val, Nat.lt_of_lt_of_le j.isLt hfit⟩)
    (i : Fin m) (hi : ∀ j : Fin (L+1), Probability.coinBlocksEquiv m (L+1) b i j = true) :
    L ≤ (decode d hd w).val.height := by
  have hblock : i.val*(L+1)+(L+1) ≤ m*(L+1) := by
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (L+1) (Nat.succ_le_of_lt i.isLt)
  let k : Fin (n-1) := ⟨i.val*(L+1), by omega⟩
  apply firstOccurrence_block_height hd w (decode d hd w).val (decode_decodes d hd w)
    k L (by dsimp [k]; omega)
  intro j hkj hjL
  let r : Fin (L+1) := ⟨j.val-k.val, by omega⟩
  let s : Fin (m*(L+1)) := finProdFinEquiv (i,r)
  have hs : b s = true := hi r
  have heq : (⟨s.val, Nat.lt_of_lt_of_le s.isLt hfit⟩ : Fin (n-1)) = j := by
    apply Fin.ext
    change r.val + (L+1)*i.val = j.val
    change (j.val - i.val*(L+1)) + (L+1)*i.val = j.val
    rw [Nat.mul_comm (L+1)]
    exact Nat.sub_add_cancel (Nat.le_of_lt hkj)
  have hg := (hgood s hs).2
  rwa [heq] at hg

/-- Reviewed target H1: a uniform word decodes to a short tree only if every
one of m disjoint iid coin blocks fails. -/
theorem uniformWordLaw_height_lt_le_exp (d : Fin n → ℕ) (hd : ValidDegree d)
    (K : ℕ) (β δ : ℝ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hmass : (∑ i : Fin n, if K < d i then (d i : ℝ) else 0) ≤ β * n)
    (m L : ℕ) (hfit : m*(L+1) ≤ n-1) (hfitδ : (m*(L+1) : ℝ) ≤ δ*n)
    (coin : PMF Bool)
    (hcoin : (coin true).toReal ≤ 1 - β/(1-δ) - δ*K/(1-δ)) :
    (uniformWordLaw d {w | (decode d hd w).val.height < L}).toReal ≤
      Real.exp (-(m:ℝ)*(coin true).toReal^(L+1)) := by
  obtain ⟨ν, hν, hfst, hsnd, hgood⟩ := exists_goodPosition_coin_coupling
    d hd K β δ hβ hδ hδ1 hmass (m*(L+1)) hfit (by exact_mod_cast hfitδ) coin hcoin
  let : IsProbabilityMeasure ν := hν
  let B := Probability.allBlocksFail m (L+1)
  let f : WordSpace d × (Fin (m*(L+1)) → Bool) → Fin m → Fin (L+1) → Bool :=
    fun z => Probability.coinBlocksEquiv m (L+1) z.2
  have hf : Measure.map f ν = Probability.boolBlocksLaw coin m (L+1) := by
    change Measure.map ((Probability.coinBlocksEquiv m (L+1)) ∘ Prod.snd) ν = _
    rw [← Measure.map_map (measurable_of_finite _) measurable_snd, hsnd,
      Probability.map_boolBlockLaw_coinBlocks]
  have hmono : ν (Prod.fst ⁻¹' {w | (decode d hd w).val.height < L}) ≤ ν (f ⁻¹' B) := by
    apply measure_mono_ae
    filter_upwards [hgood] with z hz
    intro hshort
    apply (Probability.mem_allBlocksFail m (L+1) (f z)).mpr
    intro i hi
    have hheight := height_le_of_coupled_allHeads d hd K m L hfit z.1 z.2 hz i hi
    exact (Nat.not_lt_of_ge hheight) hshort
  have hleft : ν (Prod.fst ⁻¹' {w | (decode d hd w).val.height < L}) =
      uniformWordLaw d {w | (decode d hd w).val.height < L} := by
    rw [← hfst, Measure.map_apply measurable_fst (by trivial)]
  have hright : ν (f ⁻¹' B) = Probability.boolBlocksLaw coin m (L+1) B := by
    rw [← hf, Measure.map_apply (measurable_of_finite _) (Probability.measurableSet_allBlocksFail _ _)]
  rw [hleft, hright] at hmono
  exact (ENNReal.toReal_mono (measure_ne_top _ _) hmono).trans
    (by simpa only [neg_mul] using Probability.allBlocksFail_le_exp coin m (L+1))

end CriticalTrees.FoataFuchs
