module

public import Frankl.RateCells

/-!
# The finite table of shadow estimates
-/

@[expose] public section
namespace Frankl.SignedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

/-- Each score only uses the upper bound on the shadow density. -/
structure NewCaps (N h b T : ℝ) : Prop where
  j06_00 : h ≤ 5/19*N → 3/2*b-T ≤ 37/1250*N
  j06_01 : h ≤ 1/4*N → 3/2*b-T ≤ 147/5000*N
  j06_02 : h ≤ 10/41*N → 3/2*b-T ≤ 283/10000*N
  j06_03 : h ≤ 4/17*N → 3/2*b-T ≤ 537/20000*N
  j06_04 : h ≤ 2/9*N → 3/2*b-T ≤ 609/25000*N
  j06_05 : h ≤ 1/5*N → 3/2*b-T ≤ 413/20000*N
  j06_06 : h ≤ 1/6*N → 3/2*b-T ≤ 893/50000*N
  j06_07 : h ≤ 1/7*N → 3/2*b-T ≤ 157/10000*N
  j06_08 : h ≤ 1/8*N → 3/2*b-T ≤ 37/2500*N
  j06_09 : h ≤ 2/17*N → 3/2*b-T ≤ 17/1250*N
  j06_10 : h ≤ 4/37*N → 3/2*b-T ≤ 63/5000*N
  j06_11 : h ≤ 1/10*N → 3/2*b-T ≤ 229/20000*N
  j04_00 : h ≤ 2/9*N → b-T ≤ 163/10000*N
  j04_01 : h ≤ 1/5*N → b-T ≤ 1209/100000*N
  j04_02 : h ≤ 1/7*N → b-T ≤ 267/25000*N
  j04_03 : h ≤ 1/8*N → b-T ≤ 101/10000*N
  j04_04 : h ≤ 2/17*N → b-T ≤ 931/100000*N
  j04_05 : h ≤ 4/37*N → b-T ≤ 27/3125*N
  j04_06 : h ≤ 1/10*N → b-T ≤ 793/100000*N
  j00_00 : h ≤ 1/3*N → 0*b-T ≤ 17/2500*N
  j00_01 : h ≤ 1/5*N → 0*b-T ≤ 29/5000*N
  j00_02 : h ≤ 1/7*N → 0*b-T ≤ 53/10000*N
  j00_03 : h ≤ 1/8*N → 0*b-T ≤ 51/10000*N
  j00_04 : h ≤ 2/17*N → 0*b-T ≤ 471/100000*N
  j00_05 : h ≤ 4/37*N → 0*b-T ≤ 437/100000*N
  j00_06 : h ≤ 1/10*N → 0*b-T ≤ 1/250*N

structure Inputs (α : Type*) [DecidableEq α] : Prop where
  earlier : QuarterMean.Rule α
  bounds : ∀ (V : Finset α) (A B : CubeFamily α), A ⊆ V.powerset → B ⊆ V.powerset →
    Stable A B → 3*#(cone V B) ≤ 2^#V → Controls V A B →
    NewCaps (2^#V) #(cone V B) #B (surplus V B)

variable {n : ℕ} {h b a w l r z i : ℝ}

set_option maxHeartbeats 600000 in
theorem grid (u : Scale l r z i) (s : 3*h ≤ 2^n) (v : 0 ≤ h)
    (p : 0 < b) (e : 0 ≤ a) (cross : a*h ≤ b*2^n)
    (bound : a ≤ 11*b) (low : l*(a+b) ≤ 2^n)
    (high : 2^n ≤ 64*(a+b)) (shorter : 2^n ≤ 32*(a+b) ∨ a ≤ 6*b)
    (caps : NewCaps (2^n) h b (2*w-(n:ℝ)*b))
    (one : 3/2*b-(2*w-(n:ℝ)*b) ≤ 3/100*2^n)
    (two : b-(2*w-(n:ℝ)*b) ≤ 18/1000*2^n) :
    (a+b)*lg (a+b)-a*lg a+r*b-z*a ≤ 2*(w+b) := by
  have gate {x : ℝ} (q : x*b ≤ a) : x*h ≤ 2^n := by
    apply le_of_mul_le_mul_right _ p
    linarith only [cross,mul_le_mul_of_nonneg_right q v]
  have co := caps.j00_00 (by linarith only [s])
  have q0 : 0*b ≤ a := by simpa only [zero_mul]
  rcases le_or_gt a ((12/5)*b) with bound0|u1
  · refine cell0.increment (n:=n) (w:=w) u e p low high q0 bound0 ?_ ?_ ?_
    · exact one
    · linarith only [two]
    · exact co
  rcases le_or_gt a ((17/5)*b) with bound1|u2
  · refine cell1.increment (n:=n) (w:=w) u e p low high u1.le bound1 ?_ ?_ ?_
    · exact one
    · linarith only [two]
    · exact co
  rcases le_or_gt a ((19/5)*b) with bound2|u3
  · refine cell2.increment (n:=n) (w:=w) u e p low high u2.le bound2 ?_ ?_ ?_
    · exact one
    · linarith only [two]
    · exact co
  rcases le_or_gt a (4*b) with bound3|u4
  · refine cell3.increment (n:=n) (w:=w) u e p low high u3.le bound3 ?_ ?_ ?_
    · exact caps.j06_00 (by linarith only [gate u3.le,v])
    · linarith only [two]
    · exact co
  rcases le_or_gt a ((41/10)*b) with bound4|u5
  · refine cell4.increment (n:=n) (w:=w) u e p low high u4.le bound4 ?_ ?_ ?_
    · exact caps.j06_01 (by linarith only [gate u4.le,v])
    · linarith only [two]
    · exact co
  rcases le_or_gt a ((17/4)*b) with bound5|u6
  · refine cell5.increment (n:=n) (w:=w) u e p low high u5.le bound5 ?_ ?_ ?_
    · exact caps.j06_02 (by linarith only [gate u5.le,v])
    · linarith only [two]
    · exact co
  rcases le_or_gt a ((9/2)*b) with bound6|u7
  · refine cell6.increment (n:=n) (w:=w) u e p low high u6.le bound6 ?_ ?_ ?_
    · exact caps.j06_03 (by linarith only [gate u6.le,v])
    · linarith only [two]
    · exact co
  rcases le_or_gt a (5*b) with bound7|u8
  · refine cell7.increment (n:=n) (w:=w) u e p low high u7.le bound7 ?_ ?_ ?_
    · exact caps.j06_04 (by linarith only [gate u7.le,v])
    · exact caps.j04_00 (by linarith only [gate u7.le,v])
    · exact co
  rcases le_or_gt a (6*b) with bound8|u9
  · refine cell8.increment (n:=n) (w:=w) u e p low high u8.le bound8 ?_ ?_ ?_
    · exact caps.j06_05 (by linarith only [gate u8.le,v])
    · exact caps.j04_01 (by linarith only [gate u8.le,v])
    · exact caps.j00_01 (by linarith only [gate u8.le,v])
  have reduced := shorter.resolve_right u9.not_ge
  rcases le_or_gt a (7*b) with bound9|u10
  · refine cell9.increment (n:=n) (w:=w) u e p low reduced u9.le bound9 ?_ ?_ ?_
    · exact caps.j06_06 (by linarith only [gate u9.le,v])
    · exact caps.j04_01 (by linarith only [gate u9.le,v])
    · exact caps.j00_01 (by linarith only [gate u9.le,v])
  rcases le_or_gt a (8*b) with bound10|u11
  · refine cell10.increment (n:=n) (w:=w) u e p low reduced u10.le bound10 ?_ ?_ ?_
    · exact caps.j06_07 (by linarith only [gate u10.le,v])
    · exact caps.j04_02 (by linarith only [gate u10.le,v])
    · exact caps.j00_02 (by linarith only [gate u10.le,v])
  rcases le_or_gt a ((17/2)*b) with bound11|u12
  · refine cell11.increment (n:=n) (w:=w) u e p low reduced u11.le bound11 ?_ ?_ ?_
    · exact caps.j06_08 (by linarith only [gate u11.le,v])
    · exact caps.j04_03 (by linarith only [gate u11.le,v])
    · exact caps.j00_03 (by linarith only [gate u11.le,v])
  rcases le_or_gt a ((37/4)*b) with bound12|u13
  · refine cell12.increment (n:=n) (w:=w) u e p low reduced u12.le bound12 ?_ ?_ ?_
    · exact caps.j06_09 (by linarith only [gate u12.le,v])
    · exact caps.j04_04 (by linarith only [gate u12.le,v])
    · exact caps.j00_04 (by linarith only [gate u12.le,v])
  rcases le_or_gt a (10*b) with bound13|u14
  · refine cell13.increment (n:=n) (w:=w) u e p low reduced u13.le bound13 ?_ ?_ ?_
    · exact caps.j06_10 (by linarith only [gate u13.le,v])
    · exact caps.j04_05 (by linarith only [gate u13.le,v])
    · exact caps.j00_05 (by linarith only [gate u13.le,v])
  refine cell14.increment (n:=n) (w:=w) u e p low reduced u14.le bound ?_ ?_ ?_
  · exact caps.j06_11 (by linarith only [gate u14.le,v])
  · exact caps.j04_06 (by linarith only [gate u14.le,v])
  · exact caps.j00_06 (by linarith only [gate u14.le,v])

end Frankl.SignedGap
