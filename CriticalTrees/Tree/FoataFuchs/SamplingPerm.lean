module

public import CriticalTrees.Tree.FoataFuchs.Sampling
public import CriticalTrees.Probability.UniformFiber

/-! # Position exchangeability of the actual fixed-multiplicity word law -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace CriticalTrees.FoataFuchs

variable {n : ℕ}

/-- Permuting positions preserves every exact label multiplicity. -/
noncomputable def reindexWord (d : Fin n → ℕ) (σ : Equiv.Perm (Fin (n - 1))) :
    WordSpace d ≃ WordSpace d where
  toFun w := ⟨w.val ∘ σ, by
    intro i
    rw [← w.property i]
    exact Finset.card_equiv σ (by intro k; simp only [Finset.mem_filter,
      Finset.mem_univ, true_and, Function.comp_apply])⟩
  invFun w := ⟨w.val ∘ σ.symm, by
    intro i
    rw [← w.property i]
    exact Finset.card_equiv σ.symm (by intro k; simp only [Finset.mem_filter,
      Finset.mem_univ, true_and, Function.comp_apply])⟩
  left_inv w := by apply Subtype.ext; funext k; simp
  right_inv w := by apply Subtype.ext; funext k; simp

@[simp] theorem reindexWord_apply (d : Fin n → ℕ)
    (σ : Equiv.Perm (Fin (n - 1))) (w : WordSpace d) (k : Fin (n - 1)) :
    (reindexWord d σ w).val k = w.val (σ k) := rfl

theorem map_uniformWordLaw_reindex (d : Fin n → ℕ)
    (σ : Equiv.Perm (Fin (n - 1))) :
    Measure.map (reindexWord d σ) (uniformWordLaw d) = uniformWordLaw d := by
  unfold uniformWordLaw
  rw [Probability.map_uniformOfFinset_equiv _ _ (measurable_of_countable _)]
  congr 1
  exact Finset.image_univ_of_surjective (reindexWord d σ).surjective

noncomputable def prefixFinset (d : Fin n → ℕ) (p : List (Fin n)) : Finset (WordSpace d) :=
  Finset.univ.filter (fun w => w ∈ prefixEvent d p)

@[simp] theorem mem_prefixFinset (d : Fin n → ℕ) (p : List (Fin n))
    (w : WordSpace d) : w ∈ prefixFinset d p ↔ w ∈ prefixEvent d p := by
  simp [prefixFinset]

@[simp] theorem coe_prefixFinset (d : Fin n → ℕ) (p : List (Fin n)) :
    (prefixFinset d p : Set (WordSpace d)) = prefixEvent d p := by
  ext w
  exact mem_prefixFinset d p w

theorem cond_uniformWordLaw_prefix (d : Fin n → ℕ) (p : List (Fin n))
    (hp : 0 < uniformWordLaw d (prefixEvent d p)) :
    ProbabilityTheory.cond (uniformWordLaw d) (prefixEvent d p) =
      Measure.uniformOfFinset (prefixFinset d p) := by
  have : IsFiniteMeasure (uniformWordLaw d) := by
    constructor
    rw [uniformWordLaw, Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true]
    exact lt_of_le_of_lt ENNReal.div_self_le_one (by simp)
  rw [← coe_prefixFinset] at hp ⊢
  apply Probability.cond_finset_eq_uniformOfFinset_of_pos _ _ hp
  intro x _ y _
  simp [uniformWordLaw, Measure.uniformOfFinset_apply_singleton]

theorem reindexWord_take (d : Fin n → ℕ) (σ : Equiv.Perm (Fin (n - 1)))
    (l : ℕ) (hfix : ∀ k : Fin (n - 1), k.val < l → σ k = k)
    (w : WordSpace d) :
    (List.ofFn (reindexWord d σ w).val).take l = (List.ofFn w.val).take l := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  have hil : i < l := lt_of_lt_of_le hi (List.length_take_le _ _)
  have hin : i < n - 1 := by
    simp only [List.length_take, List.length_ofFn] at hi
    omega
  simp only [List.getElem_take, List.getElem_ofFn, reindexWord_apply]
  rw [hfix ⟨i, hin⟩ hil]

theorem reindexWord_mem_prefix (d : Fin n → ℕ) (σ : Equiv.Perm (Fin (n - 1)))
    (p : List (Fin n))
    (hfix : ∀ k : Fin (n - 1), k.val < p.length → σ k = k) (w : WordSpace d) :
    reindexWord d σ w ∈ prefixFinset d p ↔ w ∈ prefixFinset d p := by
  simp only [mem_prefixFinset, prefixEvent, Set.mem_ofPred_eq,
    reindexWord_take d σ p.length hfix]

end CriticalTrees.FoataFuchs
