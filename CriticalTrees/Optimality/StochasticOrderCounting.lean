module

public import CriticalTrees.Optimality.StochasticOrderDefs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! # Assembly of a finite counting comparison over classes

This module discharges only the summation and normalization step. Its class
size and class event hypotheses must be established by the forest argument.
-/

@[expose] public section

open scoped BigOperators

namespace CriticalTrees.Optimality

/-- Cancel a common class size, retaining the empty-class case. -/
theorem scaled_event_count {a b x y p q : ℕ} (hx : x ≤ a)
    (hsize : q * b = p * a) (hevent : x * b ≤ y * a) : p * x ≤ q * y := by
  by_cases ha : a = 0
  · have hx0 : x = 0 := by omega
    simp [hx0]
  · have hmul : (p * x) * a ≤ (q * y) * a := by
      calc
        (p * x) * a = x * (p * a) := by ring
        _ = x * (q * b) := by rw [hsize]
        _ = q * (x * b) := by ring
        _ ≤ q * (y * a) := Nat.mul_le_mul_left q hevent
        _ = (q * y) * a := by ring
    exact (mul_le_mul_iff_of_pos_right (by omega : 0 < a)).mp hmul

/-- The ratio comparison from proportional total sizes and scaled event counts.
No nonemptiness premise is needed: proportional empty fibres give zero CDFs. -/
theorem count_ratio_le {a b x y p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hsize : q * b = p * a) (hevent : p * x ≤ q * y) :
    (x : ℝ) / a ≤ (y : ℝ) / b := by
  by_cases ha : a = 0
  · have hb : b = 0 := by nlinarith
    simp [ha, hb]
  · have hapos : 0 < a := by omega
    have hbpos : 0 < b := by nlinarith
    apply (div_le_div_iff₀ (by exact_mod_cast hapos) (by exact_mod_cast hbpos)).mpr
    have hcross : x * b ≤ y * a := by
      have hmul : q * (x * b) ≤ q * (y * a) := by
        calc
          q * (x * b) = (p * x) * a := by
            calc
              _ = x * (q * b) := by ring
              _ = x * (p * a) := by rw [hsize]
              _ = _ := by ring
          _ ≤ (q * y) * a := Nat.mul_le_mul_right a hevent
          _ = q * (y * a) := by ring
      exact (mul_le_mul_iff_of_pos_left hq).mp hmul
    exact_mod_cast hcross

/-- Sum the class-size identity and the within-class comparison to obtain
the CDF inequality for the original finite sets. -/
theorem finite_partition_cdf_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s t : Finset α) (event : α → Prop) [DecidablePred event]
    (key : α → β) (classes : Finset β)
    (hs : ∀ x ∈ s, key x ∈ classes) (ht : ∀ x ∈ t, key x ∈ classes)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hsize : ∀ z ∈ classes,
      q * (t.filter (fun x => key x = z)).card =
        p * (s.filter (fun x => key x = z)).card)
    (hevent : ∀ z ∈ classes,
      ((s.filter event).filter (fun x => key x = z)).card *
        (t.filter (fun x => key x = z)).card ≤
      ((t.filter event).filter (fun x => key x = z)).card *
        (s.filter (fun x => key x = z)).card) :
    ((s.filter event).card : ℝ) / s.card ≤ ((t.filter event).card : ℝ) / t.card := by
  have hsum_s := Finset.card_eq_sum_card_fiberwise (f := key) hs
  have hsum_t := Finset.card_eq_sum_card_fiberwise (f := key) ht
  have hsum_se := Finset.card_eq_sum_card_fiberwise (f := key)
    (s := s.filter event) (t := classes)
    (fun x hx => hs x (Finset.mem_filter.mp hx).1)
  have hsum_te := Finset.card_eq_sum_card_fiberwise (f := key)
    (s := t.filter event) (t := classes)
    (fun x hx => ht x (Finset.mem_filter.mp hx).1)
  apply count_ratio_le hp hq
  · rw [hsum_s, hsum_t, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl hsize
  · rw [hsum_se, hsum_te, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z hz
    apply scaled_event_count _ (hsize z hz) (hevent z hz)
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1.1, hx.2⟩

end CriticalTrees.Optimality
