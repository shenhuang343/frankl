module

public import Frankl.TwiceEdge

/-!
# Affirming the average degree test after two integer corrections
-/

@[expose] public section
namespace Frankl.TwoRounds
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable (p : DegreePlan) (F : ℝ)

noncomputable def gain (s : ℝ) :=
  linearGain (p.level s) (p.a+s) (p.D+(p.a+s)) F (tilt (p.level 0)) (jump p)
noncomputable def cost (s : ℝ) :=
  linearCost (p.level s) (p.a+s) (p.D+(p.a+s)) F (tilt (p.level 0)) (jump p)
noncomputable def fee := (p.r-p.h)*cost p F 0+(p.h+1)*cost p F 1+diff p/F^2
noncomputable def slope := 2*p.r*p.x+2*p.h+fee p F
noncomputable def unitPay := (p.a+1)*slope p F-p.D*(2*p.x+1)+gain p F 1-gain p F 0
noncomputable def bill := p.D*p.x^2+p.a*unitPay p F-gain p F 0
noncomputable def base := 2*p.x*p.mid-p.x^2+unitPay p F
noncomputable def price := p.mid^2+p.h*(1+fee p F)-fracVar (p.level 0)/F^2
noncomputable def profit := (p.r+1)*base p F-price p F
noncomputable def extra (s : ℝ) := 2*(p.x+s)+cost p F s

structure Possible : Prop where
  range : p.Range
  size : 4*(p.a+1)+2 ≤ F
  bound : p.D ≤ F
  limit : F ≤ p.D+p.a
  levels : ∀ s : ℝ, s = 0 ∨ s = 1 → |p.level s| ≤ p.a+s
  low : 5 ≤ unitPay p F
  high : 5 ≤ slope p F-unitPay p F
  fees : 0 ≤ 1+cost p F 1-cost p F 0 -
    (Int.fract (p.level 1)-Int.fract (p.level 0))^2/F^2

variable {p F} {s t J : ℝ}

lemma jump_bound (p : DegreePlan) : |jump p| ≤ 2 := by
  unfold jump
  exact (abs_sub _ _).trans (by linarith only [tilt_abs (p.level 0),tilt_abs (p.level 1)])

lemma Possible.low_line (q : Possible p F)
    (lo : s = 0 ∧ J ≤ p.a ∨ s = 1 ∧ p.a+1 ≤ J) :
    J*base p F-bill p F ≤
      (2*(p.x+s)*p.mid-(p.x+s)^2)*J - p.D*(p.x+s)^2 +
        gain p F s - 5*|J-(p.a+s)| + (1+fee p F)*J*s := by
  rcases lo with ⟨rfl,h⟩|⟨rfl,h⟩
  · rw [add_zero p.a,abs_of_nonpos (sub_nonpos.mpr h),base,bill]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr q.low)]
  have e : 2*p.mid-2*p.x+fee p F = slope p F := by
    unfold DegreePlan.mid slope
    ring
  have f : (p.a+1)*slope p F-p.D*(2*p.x+1)+gain p F 1-gain p F 0 = unitPay p F := rfl
  rw [abs_of_nonneg (sub_nonneg.mpr h),base,bill]
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr q.high),f,
    congrArg (fun z => z*J) e]

lemma Possible.point (q : Possible p F)
    (lo : s = 0 ∧ J ≤ p.a ∨ s = 1 ∧ p.a+1 ≤ J) (it : ∃ m : ℤ, t = m) :
    let y := stepAt (p.level s) t
    let c := p.x+s+y/F
    J*base p F-bill p F + extra p F s*t - (1+fee p F)*J*s ≤
      2*c*(J*p.mid+t) - (p.D+J)*c^2+(tilt (p.level 0)*J+jump p*t)*y/F^2 := by
  have e := q.low_line lo
  have g : s = 0 ∨ s = 1 := lo.imp And.left And.left
  have z : 0 ≤ s ∧ s ≤ 1 := by rcases g with rfl|rfl <;> norm_num
  have l : |p.D+(p.a+s)-F| ≤ p.a+s := by
    rw [abs_le]
    constructor <;> linarith only [q.bound,q.limit,q.range.degree,z.1]
  have h : |p.mid-(p.x+s)| ≤ 3/2*F := by
    rw [DegreePlan.mid,abs_le]
    have i := mul_le_mul_of_nonneg_left q.range.step (show 0 ≤ p.r by linarith only [q.range.order])
    constructor <;> linarith only [i,q.range.formula,q.range.large,
      q.range.upper,q.bound,q.range.size_bound.2.1,z.1,z.2]
  have a := point_budget (by linarith only [q.bound,q.range.large]) l
    (tilt_abs (p.level 0)) (jump_bound p) (q.levels s g) (by linarith only [z.2,q.size])
    it (J:=J) (S:=p.mid) (x:=p.x+s) (by unfold DegreePlan.level; ring) h
  dsimp only at a ⊢
  unfold gain at e
  unfold extra cost
  linarith only [a,e]



set_option maxHeartbeats 500000 in
lemma Possible.edge (q : Possible p F) (u y R : ℝ) (e : 0 ≤ u*(u-1))
    (i : ∃ m : ℤ, R+offset p u = m) (j : R = F*(y-p.mid-u)) :
    2*(p.mid+u)*y -
      ((p.r+1)*extra p F 0+(p.h+u)*(extra p F 1-extra p F 0))*u+
      (1+fee p F)*(p.h+u)+(tilt (p.level 0)+jump p*u)*R/F^2 ≤ y^2 + price p F := by
  have f : 0 < F := by linarith only [q.range.large,q.bound]
  have v := div_le_div_of_nonneg_right (offset_ineq p u R i) (sq_nonneg F)
  rw [show R^2/F^2=(y-p.mid-u)^2 by rw [j,mul_pow];field_simp] at v
  have l := mul_nonneg q.fees e
  unfold price extra fee DegreePlan.mid at *
  simp only [div_eq_mul_inv] at v l ⊢
  linarith only [v,l]


end Frankl.TwoRounds
