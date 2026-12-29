module

public import Frankl.TripleEquality

/-!
# System of scalar inequalities for the strict quarter threshold
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- Normalized data for the attempted failure of a weighted face inequality. -/
structure Data (h d e s m l N t u W H J : ℝ) : Prop where
  p_hmin : 0 ≤ h-1/4
  p_hmax : 0 ≤ 2/3-h
  p_d0 : 0 ≤ e
  p_d1 : 0 ≤ d-e
  p_d2 : 0 ≤ h-d
  p_d3 : 0 ≤ 1-(h+d)
  p_s0 : 0 ≤ s-1/2
  p_s1 : 0 ≤ 2*(1-h)-s
  p_s4 : 0 ≤ 4*h*(1-h)-s
  p_ml : 0 ≤ m-l
  p_l : 0 ≤ l
  p_m : 0 ≤ m
  p_z : 0 ≤ 1/2-h+m
  p_R : 0 ≤ h-m-1/4
  p_N : 0 ≤ N
  p_Nu : 0 ≤ 1/3-N
  p_Nl : 0 ≤ N+m+l+1-2*h
  p_tl : 0 ≤ t+1/2
  p_tu : 0 ≤ 1/2-h+m-t
  p_tv : 0 ≤ h-m-1/4-t
  p_ul : 0 ≤ u+1/2
  p_uv : 0 ≤ l+(h-d)/2-u
  p_um : 0 ≤ m-u
  p_joint : 0 ≤ d-u-t
  raised : J ≤ (d-e)*u+(s-d)*l+e*m
  lowF : (s-3*h*(1-h)+d*d)/4 ≤ W
  lowG : s/2+d*d-2*h*(1-h) ≤ W
  high : W ≤ s/2+d*s-2*h*(1-h)
  profile : Admissible h s
  sides : ∃ x y, Admissible (h-d) x ∧ Admissible (h+d) y ∧ s = d+(x+y)/2
  derivative : ∃ z, Admissible (2*d) z ∧ z/8-d/2+d*d ≤ W
  failed : W+(1-h)*(m+l+N) < H+J

/-- Extra constraints used if the largest direction is at least one third. -/
structure Large (h d s m l t u W H J U : ℝ) : Prop where
  slice : H ≤ d*t+(s-d)*((h-d)/2-t)+U*(h-m-1/4-t)
  twice : J ≤ d*u+(s-d)*(3/4-d-2*u+3*l/2)-(W+2*h*(1-h)-s/2-d*d)/2

structure First (h d e s m t a b H : ℝ) : Prop where
  p_sa : 0 ≤ s-d-e
  p_sb : 0 ≤ 2*e-(s-d)
  p_a : 0 ≤ a
  p_az : 0 ≤ 1/2-h+m-a
  p_ar : 0 ≤ h-m-1/4-3*a
  p_b : 0 ≤ b
  p_bz : 0 ≤ 1/2-h+m-b
  p_br : 0 ≤ h-m-1/4-7*b
  p_ab : 0 ≤ a-b
  regular : H ≤ (d-e)*t+2*(2*e-(s-d))*a+3*(s-d-e)*b

structure Next (h d e s m t a b H : ℝ) : Prop where
  p_sa : 0 ≤ s-d-2*e
  p_sb : 0 ≤ 3*e-(s-d)
  p_a : 0 ≤ a
  p_az : 0 ≤ 1/2-h+m-a
  p_ar : 0 ≤ h-m-1/4-7*a
  p_b : 0 ≤ b
  p_bz : 0 ≤ 1/2-h+m-b
  p_br : 0 ≤ h-m-1/4-15*b
  p_ab : 0 ≤ a-b
  regular : H ≤ (d-e)*t+3*(3*e-(s-d))*a+4*(s-d-2*e)*b

structure Last (h d e s m t a H : ℝ) : Prop where
  p_sa : 0 ≤ s-d-3*e
  p_a : 0 ≤ a
  p_az : 0 ≤ 1/2-h+m-a
  p_ar : 0 ≤ h-m-1/4-15*a
  regular : H ≤ (d-e)*t+(s-d+e)*a

noncomputable def firstScale (d e s : ℝ) := 2*e-(s-d)+2*(s-d-e)/3
noncomputable def nextScale (d e s : ℝ) := 2*(3*e-(s-d))/3+3*(s-d-2*e)/7


end Frankl.QuarterFC
