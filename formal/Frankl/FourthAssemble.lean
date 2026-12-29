module

public import Frankl.FourthCapSums

/-!
# From a failing weighted inequality to the polynomial constraints
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {g q f u L B μ : α → ℝ} {h d e s m l N t a b r x T W J : ℝ}

omit [DecidableEq α] in
lemma dot_lower (p : ∀ i ∈ V, 0 ≤ g i) (cost : ∀ i ∈ V, 1/2+g i-f i-u i ≤ q i)
    (v : ∑ i ∈ V, g i = s) (w : ∑ i ∈ V, (g i)^2 = T) :
    s/2+T-dot V g f-dot V g u ≤ dot V g q := by
  have b := sum_le_sum (s:=V) fun i x => mul_le_mul_of_nonneg_left (cost _ x) (p _ x)
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,← sq,v,w] at b
  unfold dot
  linarith only [b]

noncomputable def capLoss (h m l : ℝ) := max 0 (2*h-1-m-l)

variable (p : Failure V j g q L B μ h d e s T x m l)
include p

lemma Failure.margin :
    s/2+T-2*h*(1-h)+(1-h)*(m+l+capLoss h m l) <
      dot V g (down j g q L B μ d) + dot V g (high q μ d) := by
  have a := dot_lower p.pos (fun _ t => p.price t) p.full p.second
  have w : x ≤ 2*h-m-l-capLoss h m l := by
    unfold capLoss
    rcases max_choice (0:ℝ) (2*h-1-m-l) with z|z <;> rw [z] <;>
      linarith only [p.own,p.ceiling]
  linarith only [a,p.failed,mul_le_mul_of_nonneg_right w
    (sub_nonneg.mpr (between p.profile).2)]

theorem Failure.data :
    Data h d e s m l (capLoss h m l) (down j g q L B μ d j) (high q μ d j)
      (s/2+T-2*h*(1-h)) (dot V g (down j g q L B μ d)) (dot V g (high q μ d)) := by
  obtain ⟨h₁,h₂⟩ := p.range_h
  obtain ⟨s₁,s₂,s₃⟩ := p.range_s
  obtain ⟨_,d₁,d₂,_⟩ := p.drange
  obtain ⟨u₁,u₂,u₃,u₄⟩ := p.own_high
  refine ⟨sub_nonneg.mpr h₁,sub_nonneg.mpr h₂,p.nonneg,?_,sub_nonneg.mpr d₁,
    sub_nonneg.mpr d₂,sub_nonneg.mpr s₁,sub_nonneg.mpr s₂,sub_nonneg.mpr s₃,
    sub_nonneg.mpr p.ml,p.left,p.left.trans p.ml,p.small,p.rich,le_max_left ..,?_,?_,
    ?_,sub_nonneg.mpr (p.regular.cap _ p.here),
    sub_nonneg.mpr (p.regular.series.one (by decide) p.here),?_,sub_nonneg.mpr u₃,
    sub_nonneg.mpr u₂,u₄,p.toPeak.excess (fun _ w => p.joint_bound w),
    ?_,?_,?_,p.profile,p.sides,?_,p.margin⟩
  · rw [p.cut]
    exact sub_nonneg.mpr (min_le_left ..)
  · apply sub_nonneg.mpr
    exact max_le (by norm_num) (by linarith only [h₂,p.left,p.ml])
  · have a : 2*h-1-m-l ≤ capLoss h m l := le_max_right ..
    linarith only [a]
  · linarith only [p.own_low]
  · linarith only [u₁]
  · linarith only [p.stronger]
  · linarith only [p.moments.1]
  · linarith only [p.moments.2]
  obtain ⟨y,v,w⟩ := p.bonus
  exact ⟨y,v,by linarith only [w]⟩


end Frankl.QuarterFC
