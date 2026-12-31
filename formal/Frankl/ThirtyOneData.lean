module

public import Frankl.FourthZones

/-!
# Scalar conditions for the density threshold 31/128
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {x y h d e s m l N t u a b W H J : ℝ}

/-- Uniform inequalities for a failed test, before choosing either scale. -/
structure Sheet (h d e s m l N t u W H J : ℝ) : Prop where
  hbase : 31/128 ≤ h
  p_hmin : 0 ≤ h-15/64
  p_hmax : 0 ≤ 2/3-h
  p_d2 : 0 ≤ h-d
  p_d3 : 0 ≤ 1-h-d
  p_e : 0 ≤ e
  p_s0 : 0 ≤ s-1/2
  p_s1 : 0 ≤ 23*(1-h)/12-s
  p_ml : 0 ≤ m-l
  p_l : 0 ≤ l
  p_m : 0 ≤ m
  p_z : 0 ≤ 31/64-h+m
  p_R : 0 ≤ h-m-15/64
  p_zless : 0 ≤ 2*h-23/48
  p_zbase : 0 ≤ 31/128-(31/64-h+m)
  p_N : 0 ≤ N
  p_Nu : 0 ≤ 19/48-N
  p_Nl : 0 ≤ N+15/16-2*h+(7*m+17*l)/12
  p_tl : 0 ≤ t+17/96
  p_tu : 0 ≤ 31/64-h+m-t
  p_tv : 0 ≤ h-m-15/64-t
  p_ul : 0 ≤ u+1/2
  p_uv : 0 ≤ l+(h-d)/2-u
  p_um : 0 ≤ m-u
  raised : J ≤ (d-e)*u+(s-d)*l+e*m
  capR : H ≤ d*t+(s-d)*(h-m-15/64)
  capZ : H ≤ d*t+(s-d)*(31/64-h+m)
  lowF : (s-3*h*(1-h)+d*d)/4 ≤ W
  lowP : ∀ r : ℝ, r = max h (1-h)-d →
    (s-3*h*(1-h)+d*d+r*(2*e-r))/4 ≤ W
  lowJ : (s+d)/4-h*(1-h) ≤ W
  lowN : s/2-5*h*(1-h)/4+d*d/4-3*(s-d)/20-(s-d)*(s-d)/30 ≤ W
  lowR : s/2+d*d+e*e-2*h*(1-h) ≤ W
  high : W ≤ s/2+d*d+(s-d)*e-2*h*(1-h)
  profile : Admissible h s
  sides : ∃ x y, Admissible (h-d) x ∧ Admissible (h+d) y ∧
    s = d+(x+y)/2 ∧ (11/24 ≤ h+d → h+d ≤ 13/24 → min (5/8) (3/2-4*d) ≤ y)
  derivative : ∃ z, Admissible (2*d) z ∧ z/8-d/2+d*d ≤ W
  floor : s/2+d*(d+1/192-t-u) < (2*h+1/48-(7*m+17*l)/12-N)*(1-h)
  bonusFloor : 0 ≤ t+1/32 →
    s/2+d*(d+1/192-t-u+5*(m-h+d+u-2*l)/12) <
      (2*h+1/48-(7*m+17*l)/12-N)*(1-h)
  failed : W+(1-h)*((7*m+17*l)/12+N-1/48)+s/192 < H+J
  gain : 0 ≤ t+1/32 →
    W+(1-h)*((7*m+17*l)/12+N-1/48)+s/192+d*5*(m-h+d+u-2*l)/12 < H+J
  gainAlt : 0 ≤ t+1/32 →
    W+(1-h)*((7*m+17*l)/12+N-1/48)+s/192+d*5*(m-h+d-u)/12 < H+J

structure SmallHead (h d e s m t W H : ℝ) : Prop where
  p_s2 : 0 ≤ s-2*d
  second : H ≤ d*t+e*(-29*(31/64-h+m)/18+65/288+17*(h-(d+e)/2)/12-t)+
    (s-d-e)*(h-m-15/64)
  pairs : H ≤ d*t+(s-d)*(-29*(31/64-h+m)/18+65/288+17*(h-d/2)/12-t)-
    17*(W+2*h*(1-h)-s/2-d*d)/24

structure BigHead (h d s m l t u W J : ℝ) : Prop where
  useOne : 0 ≤ t+1/32 →
    J ≤ d*u+(s-d)*(3/4-d-2*u+3*l/2)-(W+2*h*(1-h)-s/2-d*d)/2
  useTwo : 0 ≤ t+1/32 →
    J ≤ d*u+(s-d)*(3/4-d-u/2-3*(h-d-m+u)/4)-(W+2*h*(1-h)-s/2-d*d)/2

/-- The two estimates on the coordinates other than a largest one. -/
structure Remainder (h d s m t H scale : ℝ) : Prop where
  inner : H ≤ d*t-17*(s-d)*t/24+41*scale*(h-m-15/64-t)/48
  outer : H ≤ d*t+17*(s-d)*(2*(h-d)-(31/64-h+m)-3*t)/48+
    29*scale*(h-m-15/64-t)/24

structure Numbers (d s t a H step : ℝ) : Prop where
  reduced : H ≤ (d-step)*t+(s-d+step)*a



end Frankl.NearQuarter
