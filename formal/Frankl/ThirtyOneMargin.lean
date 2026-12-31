module

public import Frankl.ThirtyOneWeighted

/-!
# Two strict inequalities for every available gain
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m l t u v w x y z s T r N : ℝ} {D R : CubeFamily α}
variable {f g : α → ℝ} {k n : ℕ}
variable {F G : α → CubeFamily α}
variable {q L B₀ μ A₀ U₀ : α → ℝ} {W₀ H₀ J : ℝ}

variable (p : Allocated V j g q L B₀ μ A₀ U₀ h d e s T x m l)
include p

theorem Allocated.margin (z : 1/2+1/192+d-A₀ j-U₀ j+a ≤ q j) :
    s/2 + d*(d+1/192-A₀ j-U₀ j+a) <
      (2*h+1/48-(7*m+17*l)/12-correction h m l)*(1-h) ∧
    (s/2+T-2*h*(1-h))+(1-h)*((7*m+17*l)/12+correction h m l-1/48)+s/192+d*a <
      dot V g A₀ + dot V g U₀ := by
  have r := sum_prices p.toPeak p.base.second (fun _ hi => p.bill hi) z
  have v := mul_le_mul_of_nonneg_right p.price_ceiling
    (sub_nonneg.mpr (between p.base.profile).2)
  constructor
  · linarith only [p.fixed,v,mul_le_mul_of_nonneg_left z p.base.drange.1]
  linarith only [v,r,p.failed]

theorem Allocated.sheet :
    Sheet h d e s m l (correction h m l) (A₀ j) (U₀ j) (s/2+T-2*h*(1-h))
      (dot V g A₀) (dot V g U₀) := by
  obtain ⟨h₁,h₂⟩ := p.range_h
  obtain ⟨s₁,s₂⟩ := p.range_s
  obtain ⟨_,d₁,d₂,_⟩ := p.base.drange
  obtain ⟨u₁,u₂,u₃⟩ := p.top
  have w : 1/2+1/192+d-A₀ j-U₀ j+0 ≤ q j := by
    rw [add_zero,← p.head]
    exact p.bill p.here
  have c := p.margin w
  simp only [mul_zero,add_zero] at c
  refine ⟨h₁,by linarith only [h₁],sub_nonneg.mpr h₂,sub_nonneg.mpr d₁,?_,
    p.nonneg,sub_nonneg.mpr s₁,sub_nonneg.mpr s₂,sub_nonneg.mpr p.ml,
    p.left,p.left.trans p.ml,p.small,?_,?_,?_,le_max_left ..,?_,?_,?_,
    sub_nonneg.mpr (p.z_bound p.here),sub_nonneg.mpr (p.r_bound p.here),
    ?_,sub_nonneg.mpr u₃,sub_nonneg.mpr u₂,p.toPeak.excess (fun _ w => p.combined w),
    sum_bound p.toPeak (fun _ t => p.r_bound (mem_of_mem_erase t)),
    sum_bound p.toPeak (fun _ t => p.z_bound (mem_of_mem_erase t)),
    ?_,?_,p.side.1,p.side.2,?_,?_,p.base.profile,p.center,?_,c.1,?_,c.2,?_,?_⟩
  · linarith only [d₂]
  · linarith only [p.rich]
  · linarith only [h₁]
  · linarith only [p.rich]
  · apply sub_nonneg.mpr
    exact max_le (by norm_num) (by linarith only [h₂,p.left,p.ml])
  · have a : 2*h-15/16-(7*m+17*l)/12 ≤ correction h m l := le_max_right ..
    linarith only [a]
  · have a : -(17/96) ≤ A₀ j := by rw [p.main]; exact le_max_left ..
    linarith only [a]
  · linarith only [u₁]
  · linarith only [p.base.stronger]
  · intro r t
    linarith only [p.harris r t]
  · linarith only [p.squares.1]
  · linarith only [p.squares.2]
  · obtain ⟨b,v,t⟩ := p.base.bonus
    exact ⟨b,v,by linarith only [t]⟩
  · exact fun w => (p.margin (p.bonuses w).1).1
  · intro w
    linarith only [(p.margin (p.bonuses w).1).2]
  intro w
  linarith only [(p.margin (p.bonuses w).2).2]


end Frankl.NearQuarter
