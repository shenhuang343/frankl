module

public import Frankl.SecondSaving

/-!
# Uniform relative error in the sufficient average when variance tends to zero
-/

@[expose] public section
namespace Frankl.TwoRounds
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {p : DegreePlan} {r a h : ℕ} {F u : ℝ}

lemma low_count (p : DegreePlan) (u : ℝ)
    (l : (p.r-p.h)*pairCount p u = (p.r+1)*(1-u)*p.level 0) :
    (p.r-p.h+1)*(p.a+u-pairCount p u) = (p.r+1)*(1-u)*(p.a-p.level 0) := by
  unfold pairCount at l ⊢
  linarith only [l]

lemma two_errors (p : DegreePlan) (u : ℝ)
    (v : p.Range) (d : 0 ≤ u) (w : u ≤ 1)
    (l : (p.r-p.h)*pairCount p u = (p.r+1)*(1-u)*p.level 0)
    (m : (p.h+1)*pairCount p u = (p.r+1)*u*p.level 1)
    (c : p.a ≤ (p.r+1)*(p.x-p.a)) (j : (p.r+1)*(p.x-p.a) ≤ p.a+1) :
    |p.a+u-pairCount p u-p.a*(1-u)| ≤ (p.r+1)*(1-u) ∧
      |pairCount p u-p.a*u| ≤ (p.r+1)*u := by
  have x := p.level_zero
  have y := p.level_one
  rw [v.formula,sub_self,zero_mul,add_zero] at x y
  have g := low_count p u l
  rw [x] at g
  rw [y] at m
  have r := sub_nonneg.mpr v.small.le
  have f := sub_nonneg.mpr w
  have t : 0 ≤ p.r+1 := by linarith only [v.order]
  constructor
  · have o := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c v.positive.le) f
    have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left j v.positive.le) f
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_left _ (show 0 < p.r-p.h+1 by linarith only [r]) <;>
      linarith only [g,o,b,mul_nonneg r (mul_nonneg t f),
        mul_le_mul_of_nonneg_right v.small.le f, f, mul_nonneg t f]
  have o := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c r) d
  have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left j r) d
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ (show 0 < p.h+1 by linarith only [v.positive]) <;>
    linarith only [m,o,b,mul_nonneg v.positive.le (mul_nonneg t d),
      mul_nonneg v.positive.le d,d,mul_nonneg t d]



lemma one_error {s Y : ℝ} (v : p.Range) (d : 0 ≤ u)
    (a : |Y-p.a*u| ≤ (p.r+1)*u) (h : (p.r+1)*(F-p.D) = p.D)
    (b : s = 0 ∨ s = 1) :
    |(p.r+1)*u*term p F s + Y*fracVar (p.level s) -
      (p.r+1)*u*F*fracVar (p.level s)| ≤ 4*(p.r+1)*u*fracVar (p.level s) := by
  have t : 0 ≤ p.r+1 := by linarith only [v.order]
  have c : |p.h-(p.r+1)*s| ≤ p.r+1 := by
    rw [abs_le]
    rcases b with rfl|rfl <;> constructor <;> linarith only [v.small,v.positive]
  have m := mul_le_mul_of_nonneg_left (jump_bound p) (mul_nonneg t d)
  have y := mul_le_mul_of_nonneg_right c d
  rw [← abs_of_nonneg (mul_nonneg t d),← abs_mul,abs_of_nonneg (mul_nonneg t d)] at m
  rw [← abs_of_nonneg d,← abs_mul,abs_of_nonneg d] at y
  have g : |(p.r+1)*u*(2*F-(p.D+(p.a+s))+jump p) + Y - (p.r+1)*u*F| ≤
      4*(p.r+1)*u := by
    have j := congrArg (fun x => x*u) h
    have k := congrArg (fun x => x*u) v.formula
    rw [abs_le]
    constructor <;> linarith only [j,k,(abs_le.mp m).1,(abs_le.mp m).2,
      (abs_le.mp y).1,(abs_le.mp y).2,(abs_le.mp a).1,(abs_le.mp a).2]
  rw [term,← mul_assoc,← add_mul,← sub_mul,abs_mul,abs_of_nonneg (fracVar_range (p.level s)).1]
  exact mul_le_mul_of_nonneg_right g (fracVar_range _).1

lemma spread_error (v : p.Range) (d : 0 ≤ u) (w : u ≤ 1)
    (l : (p.r-p.h)*pairCount p u = (p.r+1)*(1-u)*p.level 0)
    (m : (p.h+1)*pairCount p u = (p.r+1)*u*p.level 1)
    (c : p.a ≤ (p.r+1)*(p.x-p.a)) (j : (p.r+1)*(p.x-p.a) ≤ p.a+1)
    (h : (p.r+1)*(F-p.D) = p.D) :
    |benefit p F u-(p.r+1)*F*spread p u| ≤ 4*(p.r+1)*spread p u := by
  obtain ⟨a,b⟩ := two_errors p u v d w l m c j
  have t := abs_le.mp (one_error v (sub_nonneg.mpr w) a h (Or.inl rfl))
  have q := abs_le.mp (one_error v d b h (Or.inr rfl))
  rw [benefit,spread,abs_le]
  constructor <;> linarith only [t.1,t.2,q.1,q.2]



lemma spread_estimate (z : 4 ≤ r) (e : 2^r-1=r*a+h) (s : h < r) :
    let p := certPlan r a h
    let u := highShare r a h (root r a h)
    |benefit p (factor r) u-(p.r+1)*factor r*spread p u| ≤ 4*(p.r+1)*spread p u := by
  obtain ⟨v,b⟩ := root_spec r a h
  obtain ⟨l,m⟩ := mean_counts s v b
  obtain ⟨c,y,_⟩ := plan_match e s
  obtain ⟨w,i,_⟩ := Critical.optimal_degree (by omega) e s
  have j : 0 < a := by omega
  obtain ⟨x,t⟩ := cutoffs j s
  obtain ⟨d,g⟩ := highShare_range j w s v
  refine spread_error (plan_range z e s) d.le g.le ?_ ?_ ?_ ?_ ?_
  · rw [c];exact l
  · rw [y];exact m
  · dsimp only [certPlan]; linarith only [x]
  · dsimp only [certPlan]; linarith only [t]
  dsimp only [certPlan,factor]
  rw [add_sub_cancel_left,mul_div_cancel₀ _ (by positivity : (r+1:ℝ) ≠ 0)]

lemma spread_pos (z : 4 ≤ r) (e : 2^r-1=r*a+h) (s : h < r) :
    0 < spread (certPlan r a h) (highShare r a h (root r a h)) := by
  obtain ⟨w,i,_⟩ := Critical.optimal_degree (by omega) e s
  have j : 0 < a := by omega
  obtain ⟨v,b⟩ := root_spec r a h
  obtain ⟨c,y,_⟩ := plan_match e s
  obtain ⟨d,g⟩ := highShare_range j w s v
  obtain ⟨x,t⟩ := cutoffs j s
  have u := nonintegral_counts (by omega : 0 < r) x t b
  rw [← c,← y] at u
  unfold spread
  rcases u with h|h
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr g) h)
      (mul_nonneg d.le (fracVar_range _).1)
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr g.le) (fracVar_range _).1)
    (mul_pos d h)


end Frankl.TwoRounds
