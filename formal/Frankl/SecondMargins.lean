module

public import Frankl.SecondScale

/-!
# Uniform bounds on the two point payments and on the edge correction
-/

@[expose] public section
namespace Frankl.TwoRounds
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {p : DegreePlan} {F s : ℝ}

structure Scale (p : DegreePlan) (F : ℝ) : Prop where
  range : p.Range
  size : 4*(p.a+1)+2 ≤ F
  bound : p.D ≤ F
  limit : F ≤ p.D+p.a
  levels : ∀ s : ℝ, s = 0 ∨ s = 1 → |p.level s| ≤ p.a+s

lemma Scale.min (q : Scale p F) : 18 ≤ F := by
  linarith only [q.size,q.range.degree]

lemma Scale.pos (q : Scale p F) : 0 < F := by linarith only [q.min]

lemma Scale.term (q : Scale p F) (e : s = 0 ∨ s = 1) :
    |2*F-(p.D+(p.a+s))+jump p| ≤ F+2 := by
  have u := abs_le.mp (jump_bound p)
  rw [abs_le]
  rcases e with rfl|rfl <;> constructor <;>
    linarith only [u.1,u.2,q.limit,q.bound,q.size,q.range.degree]

lemma Scale.cost_bound (q : Scale p F) (e : s = 0 ∨ s = 1) :
    |cost p F s| ≤ 2/F := by
  have a : 0 ≤ s ∧ s ≤ 1 := by rcases e with rfl|rfl <;> norm_num
  have h : |(2*F-(p.D+(p.a+s))+jump p)*tilt (p.level s)| ≤ F+2 := by
    rw [abs_mul]
    simpa using mul_le_mul (q.term e) (tilt_abs _) (abs_nonneg (tilt (p.level s)))
      (by linarith only [q.min] : 0 ≤ F+2)
  have b : |tilt (p.level 0)*(p.a+s)| ≤ p.a+s := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ p.a+s by linarith only [q.range.degree,a.1])]
    exact mul_le_of_le_one_left (by linarith only [q.range.degree,a.1]) (tilt_abs _)
  have g : |jump p*p.level s| ≤ 2*(p.a+s) := by
    rw [abs_mul]
    exact mul_le_mul (jump_bound p) (q.levels s e) (abs_nonneg _) (by norm_num)
  rw [TwoRounds.cost,linearCost,abs_div,abs_of_nonneg (sq_nonneg F)]
  have v : 2/F = 2*F/F^2 := by field_simp [q.pos]
  rw [v]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  unfold coeff
  refine (abs_add_le _ _).trans ?_
  linarith only [abs_add_le ((2*F-(p.D+(p.a+s))+jump p)*tilt (p.level s))
    (tilt (p.level 0)*(p.a+s)),h,b,g,q.size,q.range.degree,a.2]

lemma Scale.gain_bound (q : Scale p F) (e : s = 0 ∨ s = 1) :
    |gain p F s| ≤ 1 := by
  have t : |(2*F-(p.D+(p.a+s))+jump p)*fracVar (p.level s)| ≤ F+2 := by
    rw [abs_mul,abs_of_nonneg (fracVar_range (p.level s)).1]
    simpa using mul_le_mul (q.term e) (fracVar_range (p.level s)).2
      (fracVar_range _).1 (by linarith only [q.min] : 0 ≤ F+2)
  have i : |cost p F s * p.level s| ≤ 1/2 := by
    rw [abs_mul]
    refine (mul_le_mul (q.cost_bound e) (q.levels s e) (abs_nonneg _)
      (by exact div_nonneg (by norm_num) q.pos.le)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ q.pos]
    rcases e with rfl|rfl <;> linarith only [q.size]
  have y : |(2*F-(p.D+(p.a+s))+jump p)*fracVar (p.level s)/F^2| ≤ 1/2 := by
    rw [abs_div,abs_of_nonneg (sq_nonneg F),div_le_iff₀ (pow_pos q.pos 2 : 0 < F^2)]
    nlinarith only [q.min,t]
  have v : gain p F s =
      (2*F-(p.D+(p.a+s))+jump p)*fracVar (p.level s)/F^2 - cost p F s*p.level s := by
    unfold TwoRounds.gain linearGain fixedPay TwoRounds.cost linearCost
    ring
  rw [v]
  exact (abs_sub _ _).trans (by linarith only [y,i])



lemma Scale.fee_control (q : Scale p F) :
    |fee p F| ≤ (2*(p.r+1)+1)/F := by
  have g : |diff p/F^2| ≤ 1/F := by
    rw [abs_div,abs_of_nonneg (sq_nonneg F),show 1/F = F/F^2 by field_simp [q.pos]]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    rw [diff,abs_le]
    have a := fracVar_range (p.level 0)
    have b := fracVar_range (p.level 1)
    constructor <;> linarith only [q.min,a.1,a.2,b.1,b.2]
  have t := sub_nonneg.mpr q.range.small.le
  have m : 0 ≤ p.h+1 := by linarith only [q.range.positive]
  have a := mul_le_mul_of_nonneg_left (q.cost_bound (Or.inl rfl)) t
  have b := mul_le_mul_of_nonneg_left (q.cost_bound (Or.inr rfl)) m
  unfold fee
  refine (abs_add_le _ _).trans ?_
  have y := abs_add_le ((p.r-p.h)*cost p F 0) ((p.h+1)*cost p F 1)
  rw [abs_mul,abs_mul,abs_of_nonneg t,abs_of_nonneg m] at y
  simp only [div_eq_mul_inv] at a b g ⊢
  linarith only [a,b,g,y]

lemma Scale.fee_with (q : Scale p F) {y : ℝ} (lo : 0 ≤ y) (hi : y ≤ p.a+1) :
    |y*fee p F| ≤ 5 := by
  rw [abs_mul,abs_of_nonneg lo]
  refine (mul_le_mul hi q.fee_control (abs_nonneg _) (by linarith only [q.range.degree])).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ q.pos]
  linarith only [q.range.size_bound.1,q.bound,q.size,q.range.degree]

lemma Scale.margins (q : Scale p F) :
    5 ≤ unitPay p F ∧ 5 ≤ slope p F-unitPay p F := by
  have u : unitPay p F = p.D + 2*(p.r-p.h)*(p.x-p.a) + (p.a+1)*fee p F +
      gain p F 1-gain p F 0-2*(p.x+1)*(p.D-(p.r*p.a+p.h)) := by
    unfold unitPay slope
    ring
  have v := q.range
  rw [v.formula,sub_self,mul_zero,sub_zero,← v.formula] at u
  have t := abs_le.mp (q.gain_bound (Or.inl rfl))
  have m := abs_le.mp (q.gain_bound (Or.inr rfl))
  have j : 0 ≤ p.a := by linarith only [v.degree]
  constructor
  · have y := (abs_le.mp (q.fee_with (show 0 ≤ p.a+1 by linarith only [j]) le_rfl)).1
    linarith only [u,t.2,m.1,y,v.large,mul_nonneg (sub_nonneg.mpr v.small.le)
      (sub_nonneg.mpr v.step)]
  have y := (abs_le.mp (q.fee_with j (by linarith))).2
  rw [slope]
  linarith only [u,t.1,m.2,y,v.large,v.formula,mul_nonneg v.positive.le (sub_nonneg.mpr v.step)]

lemma Scale.possible (q : Scale p F) : Possible p F := by
  refine ⟨q.range,q.size,q.bound,q.limit,q.levels,q.margins.1,q.margins.2,?_⟩
  have t := (abs_le.mp (q.cost_bound (Or.inl rfl))).2
  have m := (abs_le.mp (q.cost_bound (Or.inr rfl))).1
  have b : |Int.fract (p.level 1)-Int.fract (p.level 0)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [Int.fract_nonneg (p.level 0),Int.fract_nonneg (p.level 1),
      Int.fract_lt_one (p.level 0),Int.fract_lt_one (p.level 1)]
  have i := pow_le_one₀ (abs_nonneg _) b (n:=2)
  rw [sq_abs] at i
  have a : (Int.fract (p.level 1)-Int.fract (p.level 0))^2/F^2 ≤ 1/2 := by
    rw [div_le_iff₀ (pow_pos q.pos _)]
    nlinarith only [i,q.min]
  have w : 2/F ≤ 1/4 := (div_le_iff₀ q.pos).mpr (by linarith only [q.min])
  linarith only [t,m,a,w]

lemma Scale.profit_pos (q : Scale p F) : 0 < profit p F := by
  have v := q.range
  have e : profit p F = (p.r+1)*p.r*p.x^2 - p.h*(p.h+1) +
      (p.r+1)*unitPay p F-p.h*fee p F+fracVar (p.level 0)/F^2 := by
    unfold profit base price DegreePlan.mid
    ring
  have a : 0 ≤ p.r := by linarith only [v.order]
  have b : p.h*(p.h+1) ≤ (p.r+1)*p.r*p.x^2 := by
    rw [mul_comm p.h]
    refine (mul_le_mul (by linarith only [v.small]) v.small.le v.positive.le
      (show 0 ≤ p.r+1 by linarith only [a])).trans ?_
    exact le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (show 1 ≤ p.x by linarith only [v.lower]))
  have t : |fee p F| ≤ 3 := q.fee_control.trans ((div_le_iff₀ q.pos).mpr
    (by linarith only [q.bound,v.size_bound.2.2,q.min]))
  have c := mul_le_mul_of_nonneg_left (abs_le.mp t).2 v.positive.le
  linarith only [e,b,c,mul_le_mul_of_nonneg_left q.margins.1
    (show 0 ≤ p.r+1 by linarith only [a]),v.small,v.order,
    div_nonneg (fracVar_range (p.level 0)).1 (sq_nonneg F)]


end Frankl.TwoRounds
