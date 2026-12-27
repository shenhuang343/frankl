module

public import Frankl.Delayed

/-!
# Accounting on each layer and conversion to a drop at the destination
-/

@[expose] public section
noncomputable section
namespace Frankl
open Finset

variable {α : Type*} [DecidableEq α] {s : Finset α} {H : CubeFamily α}

theorem IsIdeal.layer (h : IsIdeal s H) (m : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (a : Finset α → ℝ) (cap : ∀ x ∈ H, 0 ≤ a x ∧ a x ≤ p) :
    (∑ x ∈ H, a x * (m : ℝ)) + p * adjusted s H m ≤
    (∑ x ∈ H, a x * (exits s H x : ℝ)) + p * (boundary s H : ℝ) := by
  have left : ∑ x ∈ H, a x * (m : ℝ) ≤
      (∑ x ∈ H, a x * (exits s H x : ℝ)) + p * (shortfall m s H : ℝ) := by
    unfold shortfall
    rw [Nat.cast_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    obtain ⟨nn,ub⟩ := cap x hx
    have n : m ≤ exits s H x + (m - exits s H x) := by omega
    have r : (m:ℝ) ≤ (exits s H x : ℝ) + ↑(m - exits s H x) := by exact_mod_cast n
    apply le_trans (mul_le_mul_of_nonneg_left r nn)
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ub (by positivity))
  have prof := mul_le_mul_of_nonneg_left (h.adjusted_bound m) hp
  rw [mul_add] at prof
  linarith

def share (b : ℝ) (r : ℕ) : ℝ := min b (1/(r:ℝ)) - min b (1/((r+1:ℕ):ℝ))

theorem share_bounds (b : ℝ) {r : ℕ} (hr : 0 < r) :
    0 ≤ share b r ∧ share b r ≤ 1/((r:ℝ)*(r+1)) := by
  have h : (0:ℝ) < (r:ℝ) := by exact_mod_cast hr
  have dec := one_div_le_one_div_of_le h (show (r:ℝ) ≤ r+1 by linarith)
  unfold share
  rw [Nat.cast_add, Nat.cast_one]
  constructor
  · exact sub_nonneg.mpr (min_le_min le_rfl dec)
  rw [show 1/((r:ℝ)*(r+1)) = 1/(r:ℝ) - 1/(r+1:ℝ) by field_simp; ring]
  rcases le_total b (1/(r+1:ℝ)) with x|x
  · rw [min_eq_left x, min_eq_left (x.trans dec), sub_self]
    exact sub_nonneg.mpr dec
  · rw [min_eq_right x]
    exact sub_le_sub (min_le_right ..) le_rfl

/-- Total share reserved on all layers crossed by an edge into class k. -/
theorem crossed_layers (b : ℝ) {l k : ℕ} (lk : l ≤ k) (bl : b ≤ 1/(l:ℝ)) :
    ∑ r ∈ Ico l k, share b r = max (b - 1/(k:ℝ)) 0 := by
  have h := sum_Ico_sub (fun r : ℕ => -min b (1/(r:ℝ))) lk
  simp only [neg_sub_neg] at h
  unfold share
  rw [h, min_eq_left bl]
  rcases le_total b (1/(k:ℝ)) with e|e
  · rw [min_eq_left e, sub_self, max_eq_right (sub_nonpos.mpr e)]
  · rw [min_eq_right e, max_eq_left (sub_nonneg.mpr e)]

theorem lateDrop_formula {j k l : ℝ} (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) :
    j * (max (1/j-1/l) 0 - max (1/k-1/l) 0 -
      max (min (1/l) (max (1/j-1/l) 0) - 1/k) 0) = lateDrop (j/k) (k/l) := by
  have x : j*(1/j-1/l) = 1-k/l*(j/k) := by field_simp
  have y : j*(1/k-1/l) = (j/k)*(1-k/l) := by field_simp
  have z : j*(1/l) = k/l*(j/k) := by field_simp
  have p : j*(1/k) = j/k := by ring
  have h := hj.le
  simp only [lateDrop,drop,mul_sub,mul_max_of_nonneg _ _ h,mul_min_of_nonneg _ _ h,
    mul_zero,x,y,z,p]
  rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ j/k), mul_zero]
  ring_nf

end Frankl
