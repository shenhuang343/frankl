module

public import Frankl.PetalGrowth

/-!
# Reciprocal pairs when a two-point choice is minimal on a quadruple
-/

@[expose] public section
namespace Frankl.DegreeBound
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {a b c d x y z w A B u v t : ℝ}

def Scale (a : ℝ) := 1 ≤ a ∧ a ≤ 4/3

lemma Scale.pos (p : Scale a) : 0 < a := lt_of_lt_of_le zero_lt_one p.1

lemma pair_fee (a b : ℝ) (p : 0 < x) (q : 0 < y) (l : 0 < A) (m : t^2 ≤ A * B) :
    2*t*a*b ≤ A*y*(a^2/x)+B*x*(b^2/y) := by
  field_simp
  apply le_of_mul_le_mul_left _ (show 0 < A from l)
  nlinarith only [sq_nonneg (A*y*a-t*x*b),
    mul_le_mul_of_nonneg_right m (sq_nonneg (x*b))]

lemma first_surplus (p : Scale a) (q : Scale b) (r : Scale c) (s : Scale d) :
    c*d ≤ (21/40)*(a+b)*c + (2/9)*(a+b)*d := by
  have h : 2 ≤ a+b := by linarith only [p.1,q.1]
  have hc := mul_le_mul_of_nonneg_right h r.pos.le
  have hd := mul_le_mul_of_nonneg_right h s.pos.le
  linarith only [hc,hd,mul_le_mul_of_nonneg_right s.2 r.pos.le,
    mul_le_mul_of_nonneg_right r.2 s.pos.le,r.pos]

lemma second_surplus (p : Scale a) (q : Scale b) (r : Scale c) (s : Scale d) :
    (b+c)*d ≤ (21/40)*a*(b+c)+(2/9)*a*d+(4/3)*b*c := by
  have h : 2 ≤ b+c := by linarith only [q.1,r.1]
  have hb := mul_le_mul_of_nonneg_right p.1 (add_nonneg q.pos.le r.pos.le)
  have hd := mul_le_mul_of_nonneg_right p.1 s.pos.le
  have t := mul_nonneg (sub_nonneg.mpr q.1) (sub_nonneg.mpr r.1)
  have l := mul_le_mul_of_nonneg_left s.2 (show 0 ≤ b+c-2/9 by linarith only [h])
  linarith only [hb,hd,t,l,h]

lemma third_surplus (p : Scale a) (q : Scale b) (r : Scale c) (s : Scale d) :
    (a+b+c)*d ≤ (4/3)*(a*b+b*c+c*a) := by
  have h := mul_le_mul_of_nonneg_left s.2
    (add_nonneg (add_nonneg p.pos.le q.pos.le) r.pos.le)
  linarith only [h,mul_le_mul_of_nonneg_left q.1 p.pos.le,
    mul_le_mul_of_nonneg_left r.1 q.pos.le,mul_le_mul_of_nonneg_left p.1 r.pos.le]



noncomputable def pairs4 (a b c d : ℝ) := 2*(a*b+a*c+a*d+b*c+b*d+c*d)

lemma four_0 (p : Scale a) (q : Scale b) (r : Scale c) (s : Scale d)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) :
    pairs4 a b c d ≤ ((7/3)*(y+z))*(a^2/x) + ((7/3)*(x+z))*(b^2/y) +
      ((7/3)*(x+y))*(c^2/z) + ((3/2)*(x+y))*(d^2/w) := by
  unfold pairs4
  linarith only [third_surplus p q r s,
    pair_fee (A:=7/3) (B:=7/3) (t:=7/3) a b hx hy (by norm_num) (by norm_num),
    pair_fee (A:=7/3) (B:=7/3) (t:=7/3) a c hx hz (by norm_num) (by norm_num),
    pair_fee (A:=7/3) (B:=7/3) (t:=7/3) b c hy hz (by norm_num) (by norm_num),
    mul_nonneg (show 0 ≤ (3/2:ℝ)*(x+y) by positivity) (div_nonneg (sq_nonneg d) hw.le)]

lemma four_1 (p : Scale a) (q : Scale b) (r : Scale c) (s : Scale d)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) :
    pairs4 a b c d ≤ (y+z+w)*(a^2/x) + ((7/3)*(x+z))*(b^2/y) +
      ((7/3)*(x+y))*(c^2/z) + ((3/2)*(x+y))*(d^2/w) := by
  unfold pairs4
  linarith only [second_surplus p q r s,
    mul_nonneg hy.le (div_nonneg (sq_nonneg d) hw.le),
    pair_fee (A:=1) (B:=7/3) (t:=61/40) a b hx hy (by norm_num) (by norm_num),
    pair_fee (A:=1) (B:=7/3) (t:=61/40) a c hx hz (by norm_num) (by norm_num),
    pair_fee (A:=1) (B:=3/2) (t:=11/9) a d hx hw (by norm_num) (by norm_num),
    pair_fee (A:=7/3) (B:=7/3) (t:=7/3) b c hy hz (by norm_num) (by norm_num)]

lemma four_2 (p : Scale a) (q : Scale b) (r : Scale c) (s : Scale d)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) :
    pairs4 a b c d ≤ (y+z+w)*(a^2/x) + (x+z+w)*(b^2/y) +
      ((7/3)*(x+y))*(c^2/z) + ((3/2)*(x+y))*(d^2/w) := by
  unfold pairs4
  linarith only [first_surplus p q r s,
    pair_fee (A:=1) (B:=1) (t:=1) a b hx hy (by norm_num) (by norm_num),
    pair_fee (A:=1) (B:=7/3) (t:=61/40) a c hx hz (by norm_num) (by norm_num),
    pair_fee (A:=1) (B:=3/2) (t:=11/9) a d hx hw (by norm_num) (by norm_num),
    pair_fee (A:=1) (B:=7/3) (t:=61/40) b c hy hz (by norm_num) (by norm_num),
    pair_fee (A:=1) (B:=3/2) (t:=11/9) b d hy hw (by norm_num) (by norm_num)]



lemma four_cost {A B C D : ℝ}
    (p : Scale a) (q : Scale b) (r : Scale c) (s : Scale d)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w)
    (u : (7/3)*(y+z) ≤ A ∨ y+z+w ≤ A)
    (v : (7/3)*(x+z) ≤ B ∨ x+z+w ≤ B)
    (e : (7/3)*(x+y) ≤ C) (f : (3/2)*(x+y) ≤ D) :
    pairs4 a b c d ≤ A*(a^2/x)+B*(b^2/y)+C*(c^2/z)+D*(d^2/w) := by
  have E := mul_le_mul_of_nonneg_right e (div_nonneg (sq_nonneg c) hz.le)
  have F := mul_le_mul_of_nonneg_right f (div_nonneg (sq_nonneg d) hw.le)
  have ka := div_nonneg (sq_nonneg a) hx.le
  have kb := div_nonneg (sq_nonneg b) hy.le
  rcases u with u|u <;> rcases v with v|v
  · linarith only [four_0 p q r s hx hy hz hw,E,F,
      mul_le_mul_of_nonneg_right u ka,mul_le_mul_of_nonneg_right v kb]
  · have l := four_1 q p r s hy hx hz hw
    rw [show pairs4 b a c d = pairs4 a b c d by unfold pairs4;ring] at l
    linarith only [l,E,F,mul_le_mul_of_nonneg_right u ka,mul_le_mul_of_nonneg_right v kb]
  · linarith only [four_1 p q r s hx hy hz hw,E,F,
      mul_le_mul_of_nonneg_right u ka,mul_le_mul_of_nonneg_right v kb]
  linarith only [four_2 p q r s hx hy hz hw,E,F,
    mul_le_mul_of_nonneg_right u ka,mul_le_mul_of_nonneg_right v kb]


end Frankl.DegreeBound
