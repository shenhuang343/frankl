module

public import Frankl.FourthExtra
public import Frankl.FourthUpper

/-!
# Analytic conditions for a failure at a fixed cut
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {g q f u L B μ : α → ℝ} {h d e s m l N t a b r x T W J : ℝ}

structure Geometry (V : Finset α) (j : α) (g : α → ℝ) (h d e s T : ℝ)
    : Prop extends Peak V j g d e s where
  largest : ∀ i ∈ V, g i ≤ d
  pairwise : ∀ i ∈ V.erase j, d + g i ≤ 1/2
  cut : e = min d (1/2-d)
  second : ∑ i ∈ V, (g i)^2 = T
  profile : Admissible h s
  sides : ∃ a b, Admissible (h-d) a ∧ Admissible (h+d) b ∧ s = d + (a+b)/2
  stronger : 5*h*(1-h)+d^2 ≤ s+4*T
  bonus : Bonus h s T d

structure Raw (V : Finset α) (j : α) (g q L B μ : α → ℝ) (h d x m l : ℝ) : Prop where
  ml : l ≤ m
  left : 0 ≤ l
  small : 0 ≤ 1/2-h+m
  rich : 0 ≤ h-m-1/4
  own : x ≤ 2*h-m-l
  ceiling : x ≤ 1
  floor : ∀ i ∈ V, 1/2 ≤ q i
  cost : ∀ i ∈ V, q i ≠ 1 → 1/2+g i-B i-μ i ≤ q i
  mass : ∀ i ∈ V, L i ≤ 1/2-h+m
  lower : -(1/2) ≤ L j
  rebate : ∀ i ∈ V, B i ≤ L i
  series : Series V L 4 (h-m-1/4)
  sliced : ∀ t ≤ L j, Series (V.erase j) (fun i => B i-((h-d)/2-t)) 3 (h-m-1/4-t)
  joint : ∀ S ⊆ V, ∑ i ∈ S, (μ i-l) ≤ m-l
  above : μ j ≤ l+(h-d)/2
  below : -(1/2) ≤ μ j
  pair : ∀ i ∈ V.erase j, 2*μ j+μ i ≤ 3/4-d-g i/2+3*l/2

structure Failure (V : Finset α) (j : α) (g q L B μ : α → ℝ)
    (h d e s T x m l : ℝ) : Prop extends
    Geometry V j g h d e s T, Raw V j g q L B μ h d x m l where
  failed : dot V g q < x*(1-h)

lemma Geometry.drange (p : Geometry V j g h d e s T) :
    0 ≤ d ∧ d ≤ h ∧ h+d ≤ 1 ∧ d ≤ 1/2 := by
  obtain ⟨a,b,u,v,_⟩ := p.sides
  have w := (between u).1
  have z := (between v).2
  exact ⟨p.head ▸ p.pos j p.here,by linarith only [w],z,by linarith only [w,z]⟩

lemma Geometry.moments (p : Geometry V j g h d e s T) : d^2 ≤ T ∧ T ≤ d*s := by
  constructor
  · rw [← p.second,← p.head]
    exact single_le_sum (f:=fun i => (g i)^2) (fun i _ => sq_nonneg _) p.here
  rw [← p.second,← p.full,mul_sum]
  exact sum_le_sum fun i v => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (p.largest i v) (p.pos _ v)

lemma Geometry.large (p : Geometry V j g h d e s T) (a : 1/3 ≤ d) : 1 ≤ s+d := by
  obtain ⟨x,y,u,v,b⟩ := p.sides
  obtain ⟨_,k,r,_⟩ := p.drange
  have t := u.small (by linarith only [a,r])
  have w := v.reflect.small (by linarith only [a,k])
  linarith only [t,w,b]

lemma Geometry.medium (p : Geometry V j g h d e s T) (a : d ≤ 1/3) (l : 1/2 ≤ s) :
    0 ≤ s-2*d := by
  rcases le_total d (1/4) with r|r
  · linarith only [l,r]
  obtain ⟨x,y,u,v,b⟩ := p.sides
  obtain ⟨_,k,w,_⟩ := p.drange
  have q := v.reflect
  rcases le_total (h-d) (1/3) with t|t
  · rcases le_total (1-(h+d)) (1/3) with z|z
    · linarith only [u.small t,q.small z,b,a]
    linarith only [v.unit (by linarith only [z]),b,u.small t,k]
  linarith only [u.reflect.unit (by linarith only [t]),
    q.small (by linarith only [k,r,t]),b,w]



variable (p : Failure V j g q L B μ h d e s T x m l)
include p

lemma Failure.x_upper : x ≤ 2*h := by linarith only [p.own,p.ml,p.left]

lemma Failure.range_h : 1/4 ≤ h ∧ h ≤ 2/3 := by
  have a := (between p.profile).2
  have v : s*(1/2) ≤ dot V g q := by
    rw [← p.full,sum_mul]
    exact sum_le_sum (fun i x => mul_le_mul_of_nonneg_left (p.floor _ x) (p.pos _ x))
  refine ⟨by linarith only [p.ml,p.left,p.rich],?_⟩
  by_contra! u
  linarith only [v,p.failed,mul_le_mul_of_nonneg_right p.ceiling (sub_nonneg.mpr a),
    p.profile.reflect.small (by linarith only [u])]

lemma Failure.range_s : 1/2 ≤ s ∧ s ≤ 2*(1-h) ∧ s ≤ 4*h*(1-h) := by
  obtain ⟨b,a⟩ := p.range_h
  have v : s*(1/2) ≤ dot V g q := by
    rw [← p.full,sum_mul]
    exact sum_le_sum (fun i x => mul_le_mul_of_nonneg_left (p.floor _ x) (p.pos _ x))
  have r : 0 ≤ 1-h := by linarith only [a]
  exact ⟨p.profile.plate (by linarith only [b]) (by linarith only [a]),
    by linarith only [v,p.failed,mul_le_mul_of_nonneg_right p.ceiling r],
    by linarith only [v,p.failed,mul_le_mul_of_nonneg_right p.x_upper r]⟩

lemma Failure.no_cap (a : 1/3 ≤ d) : q j ≠ 1 := by
  intro y
  have v : (s-d)*(1/2) ≤ dot (V.erase j) g q := by
    rw [← p.rest_weight.total,sum_mul]
    exact sum_le_sum (fun i x => mul_le_mul_of_nonneg_left (p.floor _ (mem_of_mem_erase x))
      (p.rest_weight.pos _ x))
  have r := p.failed
  unfold dot at r
  rw [← sum_erase_add _ _ p.here,p.head,y] at r
  unfold dot at v
  linarith only [v,r,p.large a,sq_nonneg (h-1/2),
    mul_le_mul_of_nonneg_right p.x_upper (sub_nonneg.mpr (between p.profile).2)]

lemma Failure.mu : μ j ≤ m := by
  have a := p.joint {j} (singleton_subset_iff.mpr p.here)
  simpa using a


end Frankl.QuarterFC
