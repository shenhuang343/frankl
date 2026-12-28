module

public import Frankl.DegreePlan

/-!
# Positivity, error estimates and margins for the integer correction
-/

@[expose] public section
namespace Frankl.DegreeBound
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


structure DegreePlan.Range (p : DegreePlan) : Prop where
  order : 4 ≤ p.r
  degree : 3 ≤ p.a
  positive : 0 < p.h
  small : p.h < p.r
  formula : p.D = p.r*p.a+p.h
  large : 15 ≤ p.D
  lower : 18/5 ≤ p.x
  step : p.a ≤ p.x
  upper : p.r*(p.x-p.a) ≤ p.a+1

variable (p : DegreePlan)

lemma DegreePlan.level_zero : p.level 0 = p.h*(p.x-p.a) + (p.D-(p.r*p.a+p.h))*p.x := by
  unfold DegreePlan.level DegreePlan.mid
  ring

lemma DegreePlan.level_one : p.level 1 = p.a+1-(p.r-p.h)*(p.x-p.a)
    + (p.D-(p.r*p.a+p.h))*(p.x+1) := by
  unfold DegreePlan.level DegreePlan.mid
  ring

lemma DegreePlan.pay_formula :
    p.unitPay = p.D + 2*(p.r-p.h)*(p.x-p.a) + (p.a+1)*p.fee +
      p.gain 1-p.gain 0-2*(p.x+1)*(p.D-(p.r*p.a+p.h)) := by
  unfold DegreePlan.unitPay DegreePlan.slope
  ring

variable {p}

lemma DegreePlan.Range.size_bound (v : p.Range) :
    (p.a+1)*(p.r+1) ≤ 2*p.D ∧ 2*(p.a+2) ≤ p.D ∧ p.r+1 ≤ p.D := by
  have t := mul_nonneg (sub_nonneg.mpr v.degree) (sub_nonneg.mpr v.order)
  constructor
  · linarith only [v.positive,v.formula,v.degree,v.order,t]
  constructor <;> linarith only [v.positive,v.formula,v.degree,v.order,t]

lemma DegreePlan.Range.level_bound (v : p.Range) (s : ℝ) (u : s = 0 ∨ s = 1) :
    |p.level s| ≤ p.a+1 := by
  have b : 0 ≤ p.x-p.a := sub_nonneg.mpr v.step
  have a := mul_nonneg v.positive.le b
  have c := mul_nonneg (sub_nonneg.mpr v.small.le) b
  rcases u with rfl|rfl
  · rw [p.level_zero,v.formula,sub_self,zero_mul,add_zero,abs_of_nonneg a]
    linarith only [v.upper,c]
  rw [p.level_one,v.formula,sub_self,zero_mul,add_zero,abs_le]
  constructor <;> linarith only [v.degree,v.upper,a,c]

lemma DegreePlan.Range.cost_bound (v : p.Range) {s : ℝ} (u : s = 0 ∨ s = 1) :
    |p.cost s| ≤ 1/p.D := by
  refine errCoeff_abs _ (by linarith only [v.large]) ?_
  rcases u with rfl|rfl <;> linarith only [v.degree]

lemma DegreePlan.Range.gain_bound (v : p.Range) {s : ℝ} (u : s = 0 ∨ s = 1) :
    |p.gain s| ≤ 1 := by
  have b : 0 < p.D := by linarith only [v.large]
  have d : p.D ≤ p.D+p.a+s := by rcases u with rfl|rfl <;> linarith only [v.degree]
  exact (errConst_abs b d (v.level_bound s u)).trans
    ((div_le_one b).mpr (by linarith only [v.size_bound.2.1,v.degree]))

lemma DegreePlan.Range.fee_bound (v : p.Range) :
    |p.fee| ≤ (p.r+1)/p.D := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr v.small.le),
    abs_of_nonneg (show 0 ≤ p.h+1 by linarith only [v.positive])]
  have l := mul_le_mul_of_nonneg_left (v.cost_bound (Or.inl rfl)) (sub_nonneg.mpr v.small.le)
  have m := mul_le_mul_of_nonneg_left (v.cost_bound (Or.inr rfl))
    (show 0 ≤ p.h+1 by linarith only [v.positive])
  linarith only [l,m,show (p.r+1)/p.D =
    (p.r-p.h)*(1/p.D)+(p.h+1)*(1/p.D) by ring]

lemma DegreePlan.Range.fee_with (v : p.Range) {y : ℝ} (lo : 0 ≤ y) (hi : y ≤ p.a+1) :
    |y*p.fee| ≤ 2 := by
  rw [abs_mul,abs_of_nonneg lo]
  have e : 0 < p.D := by linarith only [v.large]
  refine (mul_le_mul hi v.fee_bound (abs_nonneg _) (by linarith only [v.degree])).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ e]
  exact v.size_bound.1



lemma DegreePlan.Range.margins (v : p.Range) :
    4 ≤ p.unitPay ∧ 4 ≤ p.slope-p.unitPay := by
  have u := p.pay_formula
  rw [v.formula,sub_self,mul_zero,sub_zero,← v.formula] at u
  have t := abs_le.mp (v.gain_bound (Or.inl rfl))
  have m := abs_le.mp (v.gain_bound (Or.inr rfl))
  have j : 0 ≤ p.a := by linarith only [v.degree]
  constructor
  · have y := (abs_le.mp (v.fee_with (show 0 ≤ p.a+1 by linarith only [j]) le_rfl)).1
    linarith only [u,t.2,m.1,y,v.large,mul_nonneg (sub_nonneg.mpr v.small.le)
      (sub_nonneg.mpr v.step)]
  have y := (abs_le.mp (v.fee_with j (by linarith))).2
  rw [DegreePlan.slope]
  linarith only [u,t.1,m.2,y,v.large,v.formula,mul_nonneg v.positive.le (sub_nonneg.mpr v.step)]

lemma DegreePlan.Range.valid (v : p.Range) : p.Valid := by
  refine ⟨v.lower,by linarith only [v.large,v.degree],?_,v.margins.1,v.margins.2,?_⟩
  · intro s hs
    have b : 0 ≤ s ∧ s ≤ 1 := by rcases hs with rfl|rfl <;> norm_num
    rw [DegreePlan.mid,abs_le]
    constructor <;> linarith only [v.upper,v.formula,v.large,v.degree,b.1,b.2,
      mul_nonneg (show 0 ≤ p.r by linarith only [v.order]) (sub_nonneg.mpr v.step)]
  have t := (abs_le.mp (v.cost_bound (Or.inl rfl))).2
  have m := (abs_le.mp (v.cost_bound (Or.inr rfl))).1
  linarith only [t,m,one_div_le_one_div_of_le (by norm_num) v.large]

lemma DegreePlan.Range.profit_pos (v : p.Range) : 0 < p.profit := by
  have e : p.profit = (p.r+1)*p.r*p.x^2 - p.h*(p.h+1) +
      (p.r+1)*p.unitPay-p.h*p.fee := by
    unfold DegreePlan.profit DegreePlan.base DegreePlan.price DegreePlan.mid
    ring
  have a : 0 ≤ p.r := by linarith only [v.order]
  have b : p.h*(p.h+1) ≤ (p.r+1)*p.r*p.x^2 := by
    rw [mul_comm p.h]
    refine (mul_le_mul (by linarith only [v.small]) v.small.le v.positive.le
      (show 0 ≤ p.r+1 by linarith only [a])).trans ?_
    exact le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (show 1 ≤ p.x by linarith only [v.lower]))
  have t : |p.fee| ≤ 1 := v.fee_bound.trans ((div_le_one (by linarith only [v.large])).mpr
    v.size_bound.2.2)
  have c := mul_le_mul_of_nonneg_left (abs_le.mp t).2 v.positive.le
  linarith only [e,b,c,mul_le_mul_of_nonneg_left v.margins.1
    (show 0 ≤ p.r+1 by linarith only [a]),v.small,v.order]


end Frankl.DegreeBound
