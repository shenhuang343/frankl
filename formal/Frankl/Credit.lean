module

public import Frankl.Allocation

/-!
# An additional deduction in one distinguished direction

At a destination row, allocate at most γ for that row itself, then at
most 5γ across all incoming groups. The drop not used in the transfer
pays the excess even if there are arbitrarily many incoming groups.
-/

@[expose] public section
noncomputable section
namespace Frankl
open Finset

theorem four_le_power_add (h : ℕ) : 4*h ≤ 2^h+4 := by
  by_cases h2 : h < 2
  · exact (show 4*h ≤ 4 by omega).trans (Nat.le_add_left _ _)
  have two : 2 ≤ h := by omega
  induction h, two using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have big : 4 ≤ 2^n := Nat.pow_le_pow_right (show 0 < 2 by decide) hn
    rw [pow_succ]
    omega

def credit (u r : ℝ) : ℝ := max (1-2*r*u) 0

theorem credit_formula {j k l : ℝ} (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) :
    j * max (1/j-2/l) 0 = credit (j/k) (k/l) := by
  rw [mul_max_of_nonneg _ _ hj.le, mul_zero]
  unfold credit
  congr 1
  field_simp

theorem credit_exit {x y : ℝ} (hy : 0 ≤ y) :
    max (x-y) 0 - min y (max (x-y) 0) = max (x-2*y) 0 := by
  rcases le_total (x-y) 0 with low|high
  · rw [max_eq_right low,min_eq_right hy, max_eq_right (by linarith : x-2*y ≤ 0)]
    ring
  rw [max_eq_left high]
  rcases le_total (x-y) y with less|more
  · rw [min_eq_right less, max_eq_right (by linarith : x-2*y ≤ 0)]
    ring
  rw [min_eq_left more, max_eq_left (by linarith : 0 ≤ x-2*y)]
  ring

theorem credit_lateDrop {r u : ℝ} (hr : 1 ≤ r) (hu : 0 ≤ u) :
    credit u r ≤ lateDrop u r := by
  have ⟨nn,lower,_⟩ := lateDrop_basic hr hu
  exact max_le (by linarith) nn

variable {ι : Type*} {T : Finset ι} {u w : ι → ℝ}

theorem aggregate_floor (hn : ∀ x ∈ T, 0 ≤ u x)
    (ht : ∑ x ∈ T, u x ≤ 1) (hw : ∀ x ∈ T, 0 ≤ w x)
    (weight : ∑ x ∈ T, w x ≤ (#T : ℝ)/2 + 3/2)
    (many : 6 ≤ #T) {r : ℝ} (hi : r ≤ 2) :
    (∑ x ∈ T, w x * lateTau r) + ((#T : ℝ)-5)/2 ≤
    ∑ x ∈ T, lateDrop (u x) r := by
  have m : (6:ℝ) ≤ (#T:ℝ) := by exact_mod_cast many
  rw [← sum_mul]
  rcases le_total r 1 with a|b
  · rw [lateTau_small a, mul_one]
    have e : ∑ x ∈ T, lateDrop (u x) r = ∑ x ∈ T, (1-u x) :=
      sum_congr rfl fun x hx => lateDrop_small a (hn x hx) ((single_le_sum hn hx).trans ht)
    rw [e, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    linarith
  have floor := sum_le_sum (s:=T) fun x hx => (lateDrop_basic b (hn x hx)).2.1
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at floor
  have hb : lateTau r ≤ 2-r := by
    unfold lateTau tau
    rw [max_eq_left (sub_nonneg.mpr hi)]
    exact (min_le_left ..).trans (min_le_right ..)
  have bd := (mul_le_mul_of_nonneg_left hb (sum_nonneg hw)).trans
      (mul_le_mul_of_nonneg_right weight (sub_nonneg.mpr hi))
  nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*r-1 by linarith),
    mul_nonneg (show 0 ≤ (#T:ℝ)-1 by linarith) (sub_nonneg.mpr b)]

theorem group_credit (hn : ∀ x ∈ T, 0 ≤ u x)
    (ht : ∑ x ∈ T, u x ≤ 1) (hw : ∀ x ∈ T, 0 ≤ w x)
    (weight : ∑ x ∈ T, w x ≤ (#T : ℝ)/2 + 3/2)
    {r γ : ℝ} (hr : 0 ≤ r) (g0 : 0 ≤ γ) (g1 : γ ≤ 1/2)
    (pays : ∑ x ∈ T, w x * lateTau r ≤ ∑ x ∈ T, lateDrop (u x) r) :
    (∑ x ∈ T, w x * lateTau r) + γ * (∑ x ∈ T, credit (u x) r) ≤
    (∑ x ∈ T, lateDrop (u x) r) + 5*γ := by
  have ub : ∑ x ∈ T, credit (u x) r ≤ (#T:ℝ) := by
    have p := sum_le_sum (s:=T) (g:=fun _ => (1:ℝ)) fun x hx =>
      show credit (u x) r ≤ 1 from max_le (by nlinarith [hn x hx]) zero_le_one
    simpa using p
  by_cases few : #T ≤ 5
  · have five : (#T:ℝ) ≤ 5 := by exact_mod_cast few
    nlinarith
  rcases le_total r 2 with lo|big
  · have many : 6 ≤ #T := by omega
    have floor := aggregate_floor hn ht hw weight many lo
    have m : (6:ℝ) ≤ (#T:ℝ) := by exact_mod_cast many
    nlinarith [mul_le_mul_of_nonneg_left ub g0,
      mul_le_mul_of_nonneg_right g1 (show 0 ≤ (#T : ℝ)-5 by linarith)]
  have e : lateTau r ≤ 0 :=
    (min_le_left ..).trans ((min_le_right ..).trans (max_le (sub_nonpos.mpr big) le_rfl))
  rw [le_antisymm e (lateTau_bounds r).1, ← sum_mul, mul_zero, zero_add]
  have h := sum_le_sum (s:=T) fun x hx => credit_lateDrop (by linarith) (hn x hx) (r:=r)
  have p : 0 ≤ ∑ x ∈ T, credit (u x) r := sum_nonneg fun _ _ => le_max_right ..
  nlinarith


variable {α : Type*} [DecidableEq α] {A : CubeFamily α} {Z : Finset α} {i : α}

theorem arrow_weight (h : Closed A) (hz : Z ∈ A) (hi : i ∈ Z) :
    ∑ X ∈ arrows A Z i, 2*(#(extra i X Z):ℝ)*sizeRatio A Z X ≤
    (#(arrows A Z i):ℝ)/2 + 3/2 := by
  have pos : (0:ℝ) < #(gens A Z) := by exact_mod_cast gen_pos A Z
  have nonneg (X) (_ : X ∈ arrows A Z i) : 0 ≤ sizeRatio A Z X := by
    unfold sizeRatio
    positivity
  have total : ∑ X ∈ arrows A Z i, sizeRatio A Z X ≤ 1 := by
    simp only [sizeRatio, ← sum_div]
    rw [div_le_iff₀ pos, one_mul]
    exact_mod_cast arrows_total hz i
  have four (X) (hx : X ∈ arrows A Z i) :
      4*(#(extra i X Z):ℝ)*sizeRatio A Z X ≤
      ((2:ℝ)^#(extra i X Z)+4)*sizeRatio A Z X :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast four_le_power_add #(extra i X Z)) (nonneg X hx)
  by_cases row : Z.erase i ∈ A
  · obtain ⟨ho,c⟩ := arrow_empty hi row
    have le (X) (hx : X ∈ (arrows A Z i).erase (Z.erase i)) :
        2*(#(extra i X Z):ℝ)*sizeRatio A Z X ≤ 1/2+2*sizeRatio A Z X := by
      have member := mem_of_mem_erase hx
      have ca := (arrow_count hz member).trans (card_filter_le _ _)
      have ub : (2:ℝ)^#(extra i X Z)*sizeRatio A Z X ≤ 1 := by
        rw [sizeRatio, ← mul_div_assoc, div_le_iff₀ pos, one_mul, mul_comm]
        exact_mod_cast ca
      linarith [four X member]
    have g := sum_le_sum le
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, card_erase_of_mem ho,
      Nat.cast_sub (card_pos.mpr ⟨_,ho⟩), Nat.cast_one] at g
    rw [← sum_erase_add _ _ ho] at total ⊢
    rw [c,Nat.cast_zero, mul_zero, zero_mul,add_zero]
    linarith [nonneg _ ho]
  have le (X) (hx : X ∈ arrows A Z i) :
      2*(#(extra i X Z):ℝ)*sizeRatio A Z X ≤ 1/2+(3/2)*sizeRatio A Z X := by
    have ca := arrow_count_extra h hz hx row
    have ub : ((2:ℝ)^#(extra i X Z)+1)*sizeRatio A Z X ≤ 1 := by
      rw [sizeRatio, ← mul_div_assoc, div_le_iff₀ pos, one_mul, mul_comm]
      exact_mod_cast ca
    linarith [four X hx]
  have g := sum_le_sum le
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at g
  linarith

/-- One special direction. The 6γ covers the destination and a share
of the credits to all sources. Other directions still use arrows_late. -/
theorem arrows_credit (h : Closed A) (hz : Z ∈ A) (hi : i ∈ Z)
    {r γ : ℝ} (hr : 0 ≤ r) (g0 : 0 ≤ γ) (g1 : γ ≤ 1/2) :
    (∑ X ∈ arrows A Z i, (2*(#(extra i X Z) : ℝ)*sizeRatio A Z X)*lateTau r) +
    γ * (credit 1 r + ∑ X ∈ arrows A Z i, credit (sizeRatio A Z X) r) ≤
    (∑ X ∈ arrows A Z i, lateDrop (sizeRatio A Z X) r) + 6*γ := by
  have pos : (0:ℝ) < #(gens A Z) := by exact_mod_cast gen_pos A Z
  have nonneg (X) (_ : X ∈ arrows A Z i) : 0 ≤ sizeRatio A Z X := by
    unfold sizeRatio
    positivity
  have total : ∑ X ∈ arrows A Z i, sizeRatio A Z X ≤ 1 := by
    simp only [sizeRatio, ← sum_div]
    rw [div_le_iff₀ pos, one_mul]
    exact_mod_cast arrows_total hz i
  have res := group_credit nonneg total (fun X hx => by
      have p := nonneg X hx
      exact mul_nonneg (by positivity) p)
    (arrow_weight h hz hi) hr g0 g1 (arrows_late h hz hi r)
  have goal : credit 1 r ≤ 1 := max_le (by linarith) zero_le_one
  linarith [mul_le_mul_of_nonneg_left goal g0]

end Frankl
