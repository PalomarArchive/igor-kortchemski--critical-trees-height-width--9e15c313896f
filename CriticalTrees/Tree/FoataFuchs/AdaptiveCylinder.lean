module

public import CriticalTrees.Tree.FoataFuchs.SamplingPerm
public import Mathlib.Logic.Equiv.Fintype

/-! # Moving history-determined distinct observations to a word prefix

The coordinate permutation depends only on the observed letters. Those letters
can be recovered from the permuted prefix, so the operation is injective on the
specified event. No independence of adaptively chosen coordinates is assumed.
-/

@[expose] public section

open scoped Classical

namespace CriticalTrees.FoataFuchs

theorem card_le_prefix_avoiding_of_cylinders {n L : ℕ} (d : Fin n → ℕ)
    (hL : L ≤ n - 1) (a : Fin n) (S : Finset (WordSpace d))
    (history : WordSpace d → Fin L → Fin n)
    (positions : (Fin L → Fin n) → Fin L → Fin (n - 1))
    (hinj : ∀ w ∈ S, Function.Injective (positions (history w)))
    (hobs : ∀ w ∈ S, ∀ i, w.val (positions (history w) i) = history w i)
    (havoid : ∀ w ∈ S, ∀ i, history w i ≠ a) :
    S.card ≤ (Finset.univ.filter (fun w : WordSpace d =>
      ∀ i : Fin L, w.val ⟨i.val, Nat.lt_of_lt_of_le i.isLt hL⟩ ≠ a)).card := by
  let e : Fin L → Fin (n - 1) := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hL⟩
  have he : Function.Injective e := by
    intro i j hij
    exact Fin.ext (congrArg (fun x : Fin (n - 1) => x.val) hij)
  let σ : (Fin L → Fin n) → Equiv.Perm (Fin (n - 1)) := fun b =>
    if h : Function.Injective (positions b) then
      Classical.choose (Equiv.Perm.exists_extending_pair e (positions b) he h)
    else Equiv.refl _
  have hσ (w : WordSpace d) (hw : w ∈ S) (i : Fin L) :
      σ (history w) (e i) = positions (history w) i := by
    dsimp only [σ]
    rw [dite_eq_left (hinj w hw)]
    exact Classical.choose_spec (Equiv.Perm.exists_extending_pair e _ he (hinj w hw)) i
  let F : WordSpace d → WordSpace d := fun w => reindexWord d (σ (history w)) w
  have hprefix (w : WordSpace d) (hw : w ∈ S) (i : Fin L) :
      (F w).val (e i) = history w i := by
    change w.val (σ (history w) (e i)) = _
    rw [hσ w hw i]
    exact hobs w hw i
  apply Finset.card_le_card_of_injOn F
  · intro w hw
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro i
    change (F w).val (e i) ≠ a
    rw [hprefix w hw i]
    exact havoid w hw i
  · intro w hw v hv hF
    have hh : history w = history v := by
      funext i
      rw [← hprefix w hw i, ← hprefix v hv i, hF]
    have heq : reindexWord d (σ (history v)) w = reindexWord d (σ (history v)) v := by
      simpa only [F, hh] using hF
    exact (reindexWord d (σ (history v))).injective heq

end CriticalTrees.FoataFuchs
