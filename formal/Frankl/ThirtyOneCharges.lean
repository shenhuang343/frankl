module

public import Frankl.ThirtyOneShift

/-!
# Upper excess, price and two gains on the distinguished column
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

lemma Allocated.top :
    -(1/2) ≤ U₀ j ∧ U₀ j ≤ m ∧ U₀ j ≤ l+(h-d)/2 := by
  rw [p.ownPart]
  split
  · exact ⟨by norm_num,by linarith only [p.ml,p.left],
      by linarith only [p.left,p.base.drange.2.1]⟩
  exact ⟨p.below,p.top_limit,p.above⟩

lemma Allocated.bill (hi : i ∈ V) :
    1/2+1/192+g i-A₀ i-U₀ i ≤ q i := by
  by_cases o : i = j
  · subst i
    rw [p.main,p.ownPart]
    by_cases a : q j = 23/24
    · rw [ite_eq_left a,ite_eq_left a,a,p.head]
      linarith only [le_max_right (-(17/96)) (d-29/64)]
    rw [ite_eq_right a,ite_eq_right a]
    linarith only [p.cost j hi a,le_max_right (-(17/96)) (B₀ j)]
  have z := mem_erase.mpr ⟨o,hi⟩
  rw [p.other i z,p.otherPart i z]
  by_cases a : q i = 23/24
  · rw [ite_eq_left a,ite_eq_left a,a]
    linarith
  rw [ite_eq_right a,ite_eq_right a]
  exact p.cost i hi a

lemma Allocated.bonuses (y : 0 ≤ A₀ j+1/32) :
    1/2+1/192+d-A₀ j-U₀ j+5*(m-h+d+U₀ j-2*l)/12 ≤ q j ∧
      1/2+1/192+d-A₀ j-U₀ j+5*(m-h+d-U₀ j)/12 ≤ q j := by
  obtain ⟨o,b,u⟩ := p.when_high y
  rw [b,u]
  exact ⟨p.bonus1 o,p.bonus2 o⟩

lemma Allocated.active (hi : i ∈ V) (a : q i ≠ 23/24) : U₀ i = μ i := by
  by_cases o : i = j
  · subst i
    rw [p.ownPart,ite_eq_right a]
  rw [p.otherPart i (mem_erase.mpr ⟨o,hi⟩),ite_eq_right a]

lemma Allocated.inactive (hi : i ∈ V) (a : q i = 23/24) : U₀ i ≤ 0 := by
  by_cases o : i = j
  · subst i
    rw [p.ownPart,ite_eq_left a]
  rw [p.otherPart i (mem_erase.mpr ⟨o,hi⟩),ite_eq_left a]
  exact allowance_le ..

theorem Allocated.combined (w : S ⊆ V) : ∑ i ∈ S, (U₀ i-l) ≤ m-l := by
  let K := S.filter fun i => q i ≠ 23/24
  have v : K ⊆ S := filter_subset ..
  have a : ∑ i ∈ S \ K, (U₀ i-l) ≤ 0 := by
    refine sum_nonpos fun i t => ?_
    obtain ⟨z,y⟩ := mem_sdiff.mp t
    have b : q i = 23/24 := Classical.byContradiction fun k => y (mem_filter.mpr ⟨z,k⟩)
    exact sub_nonpos.mpr ((p.inactive (w z) b).trans p.left)
  have b : (∑ i ∈ K, (U₀ i-l)) = ∑ i ∈ K, (μ i-l) := by
    exact sum_congr rfl fun i t => by rw [p.active (w (v t)) (mem_filter.mp t).2]
  rw [← sum_sdiff v,b]
  linarith only [a,p.joint K (v.trans w)]

theorem Allocated.upper_two (r : 5/16 ≤ d) (y : 0 ≤ A₀ j+1/32) (hi : i ∈ V.erase j) :
    U₀ i ≤ 3/4-d-g i/2-2*U₀ j+3*l/2 ∧
    U₀ i ≤ 3/4-d-g i/2-U₀ j/2-3*(h-d-m+U₀ j)/4 := by
  rw [(p.when_high y).2.2,p.otherPart i hi]
  split
  · rw [allowance,ite_eq_left r]
    have w := min_le_right (0:ℝ) (1/2-d/2-3*(h-d)/4-m/2)
    constructor <;> linarith only [w,p.base.pairwise _ hi,p.top_limit,p.above]
  exact p.pair i hi


end Frankl.NearQuarter
