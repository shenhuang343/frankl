module

public import Frankl.IntegerResidual

/-!
# The two affine bounds for classes selected by the point degrees
-/

@[expose] public section
namespace Frankl.DegreeBound
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


structure DegreePlan where
  r : ℝ
  a : ℝ
  h : ℝ
  D : ℝ
  x : ℝ

variable (p : DegreePlan)

noncomputable def DegreePlan.mid := (p.r+1)*p.x+p.h
noncomputable def DegreePlan.level (s : ℝ) :=
  (p.D+p.a+s)*(p.x+s) - (p.a+s)*p.mid
noncomputable def DegreePlan.gain (s : ℝ) := errConst (p.level s) (p.D+p.a+s)
noncomputable def DegreePlan.cost (s : ℝ) := errCoeff (p.level s) (p.D+p.a+s)
noncomputable def DegreePlan.fee := (p.r-p.h)*p.cost 0+(p.h+1)*p.cost 1
noncomputable def DegreePlan.slope := 2*p.r*p.x+2*p.h+p.fee
noncomputable def DegreePlan.unitPay := (p.a+1)*p.slope-p.D*(2*p.x+1)+p.gain 1-p.gain 0
noncomputable def DegreePlan.bill := p.D*p.x^2+p.a*p.unitPay-p.gain 0
noncomputable def DegreePlan.base := 2*p.x*p.mid-p.x^2+p.unitPay
noncomputable def DegreePlan.price := p.mid^2+p.h*(1+p.fee)
noncomputable def DegreePlan.profit := (p.r+1)*p.base-p.price
noncomputable def DegreePlan.test (s t : ℝ) :=
  p.x+s+perturb (p.level s) (p.D+p.a+s) t
noncomputable def DegreePlan.extra (s : ℝ) := 2*(p.x+s)+p.cost s

structure DegreePlan.Valid : Prop where
  floor : 18/5 ≤ p.x
  size : 18 ≤ p.D+p.a
  rates : ∀ s : ℝ, s = 0 ∨ s = 1 → |p.mid-(p.x+s)| ≤ 3/2*(p.D+p.a+s)
  low : 4 ≤ p.unitPay
  high : 4 ≤ p.slope-p.unitPay
  fees : 0 ≤ 1+p.cost 1-p.cost 0

variable {p} {s t J : ℝ}

lemma DegreePlan.test_bounds (q : p.Valid) (g : s = 0 ∨ s = 1) (t : ℝ) :
    p.x-1/18 ≤ p.test s t ∧ p.test s t ≤ p.x+1+1/18 := by
  have z : 0 ≤ s ∧ s ≤ 1 := by rcases g with rfl|rfl <;> norm_num
  have b : 18 ≤ p.D+p.a+s := by linarith only [q.size,z.1]
  have e := perturb_abs (p.level s) t (show 0 < p.D+p.a+s by linarith only [b])
  have u := abs_le.mp (e.trans (one_div_le_one_div_of_le (by norm_num) b))
  unfold DegreePlan.test
  constructor <;> linarith only [u.1,u.2,z.1,z.2]

lemma DegreePlan.lower_line (q : p.Valid)
    (lo : s = 0 ∧ J ≤ p.a ∨ s = 1 ∧ p.a+1 ≤ J) :
    J*p.base-p.bill ≤
      (2*(p.x+s)*p.mid-(p.x+s)^2)*J - p.D*(p.x+s)^2 +
        p.gain s - 4*|J-(p.a+s)| + (1+p.fee)*J*s := by
  rcases lo with ⟨rfl,h⟩|⟨rfl,h⟩
  · rw [add_zero p.a,abs_of_nonpos (sub_nonpos.mpr h),DegreePlan.base,DegreePlan.bill]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr q.low)]
  have e : 2*p.mid-2*p.x+p.fee = p.slope := by
    unfold DegreePlan.mid DegreePlan.slope
    ring
  have f : (p.a+1)*p.slope-p.D*(2*p.x+1)+p.gain 1-p.gain 0 = p.unitPay := rfl
  rw [abs_of_nonneg (sub_nonneg.mpr h),DegreePlan.base,DegreePlan.bill]
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr q.high),f,
    congrArg (fun z => z*J) e]

lemma DegreePlan.point (q : p.Valid)
    (lo : s = 0 ∧ J ≤ p.a ∨ s = 1 ∧ p.a+1 ≤ J) (it : ∃ m : ℤ, t = m) :
    let c := p.test s t
    J*p.base-p.bill + p.extra s*t - (1+p.fee)*J*s ≤
      2*c*(J*p.mid+t) - (p.D+J)*c^2 := by
  have e := DegreePlan.lower_line q lo
  have g : s = 0 ∨ s = 1 := lo.imp And.left And.left
  have z : 0 ≤ s := by rcases g with rfl|rfl <;> norm_num
  have h := star_budget (show 1 ≤ p.D+p.a+s by linarith only [q.size,z])
    (q.rates s g) (D:=p.D) (j:=p.a+s) (by ring) (l:=p.level s) rfl it (J:=J)
  dsimp only [DegreePlan.test]
  unfold DegreePlan.gain at e
  unfold DegreePlan.extra DegreePlan.cost
  linarith only [h,e]



lemma DegreePlan.edge (q : p.Valid) (u y : ℝ) (e : 0 ≤ u*(u-1)) :
    2*(p.mid+u)*y -
      ((p.r+1)*p.extra 0+(p.h+u)*(p.extra 1-p.extra 0))*u+
      (1+p.fee)*(p.h+u) ≤ y^2 + p.price := by
  have l := mul_nonneg q.fees e
  unfold DegreePlan.price DegreePlan.extra DegreePlan.mid DegreePlan.fee
  linarith only [l,sq_nonneg ((p.r+1)*p.x+p.h+u-y)]


end Frankl.DegreeBound
