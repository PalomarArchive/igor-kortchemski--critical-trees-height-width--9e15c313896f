module

public import CriticalTrees.Walk.Vervaat

/-!
# Bounds for cyclic bridge paths

The source's exact equality between the Vervaat maximum and the bridge range
is false at the terminal offset -1. The upper bound needed by the width proof
is valid, and is proved here for every prefix of every cyclic rotation.
-/

@[expose] public section
namespace CriticalTrees

/-- If all bridge prefix sums lie in `[L,U]`, every rotated prefix is at most
`U-L`. The total increment -1 makes the wrapped branch only smaller. -/
theorem sum_take_rotate_le_of_bounds {x : List ℤ} {n i k : ℕ}
    (hx : x ∈ bridgeWords n) (hi : i < n) (hk : k ≤ n) {L U : ℤ}
    (hL : ∀ j ≤ n, L ≤ (x.take j).sum)
    (hU : ∀ j ≤ n, (x.take j).sum ≤ U) :
    ((x.rotate i).take k).sum ≤ U - L := by
  have hlen := hx.1
  have hs := hx.2.2
  have hrot := sum_take_rotate x (i := i) (k := k) (by omega) (by omega)
  rw [hlen] at hrot
  rw [hrot]
  split_ifs with h
  · have hlo := hL i (by omega)
    have hup := hU (i + k) (by omega)
    omega
  · have hlo := hL i (by omega)
    have hup := hU (k - (n - i)) (by omega)
    omega

/-- The Vervaat excursion obeys the same bridge-range upper bound. -/
theorem sum_take_vervaatWord_le_of_bounds {n : ℕ} (x : bridgeWords n) {k : ℕ}
    (hk : k ≤ n) {L U : ℤ}
    (hL : ∀ j ≤ n, L ≤ (x.val.take j).sum)
    (hU : ∀ j ≤ n, (x.val.take j).sum ≤ U) :
    ((vervaatWord x).take k).sum ≤ U - L :=
  sum_take_rotate_le_of_bounds x.property (vervaatIndex x).isLt hk hL hU

/-- A uniform absolute bridge bound gives the factor-two excursion bound used
in the universal width proof. -/
theorem sum_take_vervaatWord_le_two_mul {n : ℕ} (x : bridgeWords n) {k : ℕ}
    (hk : k ≤ n) {B : ℤ} (hB : ∀ j ≤ n, |(x.val.take j).sum| ≤ B) :
    ((vervaatWord x).take k).sum ≤ 2 * B := by
  have h := sum_take_vervaatWord_le_of_bounds x hk
    (L := -B) (U := B)
    (fun j hj => (abs_le.mp (hB j hj)).1)
    (fun j hj => (abs_le.mp (hB j hj)).2)
  omega

/-- Real thresholds obey the same range estimate, so width estimates need no
rounding convention when passing from discrete walks to linear scales. -/
theorem sum_take_rotate_real_le_of_bounds {x : List ℤ} {n i k : ℕ}
    (hx : x ∈ bridgeWords n) (hi : i < n) (hk : k ≤ n) {L U : ℝ}
    (hL : ∀ j ≤ n, L ≤ ((x.take j).sum : ℝ))
    (hU : ∀ j ≤ n, ((x.take j).sum : ℝ) ≤ U) :
    (((x.rotate i).take k).sum : ℝ) ≤ U - L := by
  have hlen := hx.1
  have hs : (x.sum : ℝ) = -1 := by exact_mod_cast hx.2.2
  have hrot := sum_take_rotate x (i := i) (k := k) (by omega) (by omega)
  rw [hlen] at hrot
  rw [hrot]
  split_ifs with h
  · simp only [Int.cast_sub]
    linarith [hL i (by omega), hU (i + k) (by omega)]
  · simp only [Int.cast_add, Int.cast_sub]
    linarith [hL i (by omega), hU (k - (n - i)) (by omega)]

/-- Real absolute bounds on the original bridge control each transformed
prefix with factor two. -/
theorem sum_take_vervaatWord_real_le_two_mul {n : ℕ} (x : bridgeWords n) {k : ℕ}
    (hk : k ≤ n) {B : ℝ}
    (hB : ∀ j ≤ n, |((x.val.take j).sum : ℝ)| ≤ B) :
    (((vervaatWord x).take k).sum : ℝ) ≤ 2 * B := by
  have h := sum_take_rotate_real_le_of_bounds x.property (vervaatIndex x).isLt hk
    (L := -B) (U := B)
    (fun j hj => (abs_le.mp (hB j hj)).1)
    (fun j hj => (abs_le.mp (hB j hj)).2)
  change (((x.val.rotate (vervaatIndex x)).take k).sum : ℝ) ≤ _
  linarith

end CriticalTrees
