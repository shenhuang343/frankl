module

public import Frankl.SecondBound

/-!
# The exact decrease from the average obtained with the two original weights
-/

@[expose] public section
namespace Frankl.TwoRounds
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def pairCount (p : DegreePlan) (u : ℝ) :=
  (p.r+1)*(p.a+1)*u-p.h*(p.a+u)

noncomputable def spread (p : DegreePlan) (u : ℝ) :=
  (1-u)*fracVar (p.level 0) + u*fracVar (p.level 1)

noncomputable def term (p : DegreePlan) (F s : ℝ) :=
  (2*F-(p.D+(p.a+s))+jump p)*fracVar (p.level s)

noncomputable def benefit (p : DegreePlan) (F u : ℝ) :=
  (p.r+1)*((1-u)*term p F 0+u*term p F 1) +
    (p.a+u-pairCount p u)*fracVar (p.level 0)+pairCount p u*fracVar (p.level 1)

variable {p : DegreePlan} {F : ℝ} {r a h : ℕ}

lemma adjustment (p : DegreePlan) (F u : ℝ) :
    (p.a+u)*profit p F-(p.r+1)*bill p F =
    ((p.a+u)*p.regularRate-(p.r+1)*p.regularDebt) +
      (p.r+1)*((1-u)*gain p F 0+u*gain p F 1) + pairCount p u*fee p F +
      (p.a+u)*fracVar (p.level 0)/F^2 := by
  dsimp only [profit,bill,base,price,unitPay,slope,pairCount,DegreePlan.mid,
    DegreePlan.regularRate,DegreePlan.regularDebt,DegreePlan.regularPay]
  ring

lemma adjust_gain (p : DegreePlan) (F s : ℝ) :
    gain p F s = term p F s/F^2 - cost p F s*p.level s := by
  unfold gain linearGain fixedPay cost linearCost term
  ring

lemma exact_gain (p : DegreePlan) (F u : ℝ)
    (b : (p.a+u)*p.regularRate = (p.r+1)*p.regularDebt)
    (l : (p.r-p.h)*pairCount p u = (p.r+1)*(1-u)*p.level 0)
    (m : (p.h+1)*pairCount p u = (p.r+1)*u*p.level 1) :
    (p.a+u)*profit p F-(p.r+1)*bill p F = benefit p F u/F^2 := by
  rw [adjustment,b,sub_self,zero_add,adjust_gain,adjust_gain,fee,benefit,diff]
  simp only [div_eq_mul_inv]
  linarith only [congrArg (fun t => t*cost p F 0) l,congrArg (fun t => t*cost p F 1) m]

lemma identity (e : 2^r-1=r*a+h) (s : h < r) (F : ℝ) :
    let p := certPlan r a h
    let z := root r a h
    meanBound r a h z*profit p F-(r+1:ℝ)*bill p F =
      benefit p F (highShare r a h z)/F^2 := by
  obtain ⟨v,u⟩ := root_spec r a h
  obtain ⟨l,m⟩ := mean_counts s v u
  obtain ⟨c,b,f⟩ := plan_match e s
  refine exact_gain (certPlan r a h) F (highShare r a h (root r a h)) f ?_ ?_
  · rw [c];exact l
  rw [b];exact m

theorem corrected_formula (z : 4 ≤ r) (e : 2^r-1=r*a+h) (s : h < r)
    (l : factor r ≤ F) (w : F ≤ den r+a) :
    let p := certPlan r a h
    let t := root r a h
    target r a h F = meanBound r a h t -
      benefit p F (highShare r a h t)/(F^2 * profit p F) := by
  have m := (full_scale z e s l w).profit_pos
  dsimp only [target]
  rw [← div_div]
  rw [div_eq_iff m.ne',sub_mul,div_mul_cancel₀ _ m.ne']
  linarith only [identity e s F]


end Frankl.TwoRounds
