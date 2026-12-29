module

public import Frankl.FourthCap

/-!
# All pair and subset constraints survive the cap
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {g q f u L B μ : α → ℝ} {h d e s m l N t a b r x T W J : ℝ}

variable (p : Failure V j g q L B μ h d e s T x m l)
include p

lemma Failure.joint_bound (w : S ⊆ V) :
    ∑ i ∈ S, (high q μ d i - l) ≤ m-l := by
  let K := S.filter (fun i => q i ≠ 1)
  have v : K ⊆ S := filter_subset ..
  have a : ∑ i ∈ S \ K, (high q μ d i - l) ≤ 0 := by
    refine sum_nonpos fun i t => ?_
    obtain ⟨x,y⟩ := mem_sdiff.mp t
    have b : q i = 1 := Classical.byContradiction fun k => y (mem_filter.mpr ⟨x,k⟩)
    rw [high,ite_eq_left b]
    split <;> linarith only [p.left]
  have b : (∑ i ∈ K, (high q μ d i - l)) = ∑ i ∈ K, (μ i-l) := by
    exact sum_congr rfl fun i t => by rw [high,ite_eq_right (mem_filter.mp t).2]
  rw [← sum_sdiff v,b]
  linarith only [a,p.joint K (v.trans w)]

lemma Failure.pair_bound (a : 1/3 ≤ d) (hi : i ∈ V.erase j) :
    2*high q μ d j + high q μ d i ≤ 3/4-d-g i/2+3*l/2 := by
  unfold high
  rw [ite_eq_right (p.no_cap a)]
  by_cases w : q i = 1
  · rw [ite_eq_left w,ite_eq_left a]
    linarith only [a,p.mu,p.rich,p.above,p.pairwise i hi,p.range_h.2]
  rw [ite_eq_right w]
  exact p.pair i hi

lemma Failure.shift_bound (a : 1/3 ≤ d) :
    Series (V.erase j) (fun i => down j g q L B μ d i - ((h-d)/2-down j g q L B μ d j))
      3 (h-m-1/4-down j g q L B μ d j) := by
  have t : down j g q L B μ d j ≤ L j := by
    rw [down,ite_eq_right (p.no_cap a),ite_eq_left rfl]
    exact min_le_left ..
  refine (p.sliced _ t).shifted (sub_nonneg.mpr
    (t.trans (p.series.one (by decide) p.here))) ?_
  intro i hi
  by_cases w : q i = 1
  · right
    rw [down,ite_eq_left w,ite_eq_left a]
    linarith only [p.pairwise i hi,p.small,p.left,p.ml,a]
  left
  refine sub_le_sub ?_ le_rfl
  rw [down,ite_eq_right w,ite_eq_right (mem_erase.mp hi).1]
  exact min_le_left ..

theorem Failure.extra (a : 1/3 ≤ d) :
    ExtraBounds V j g (down j g q L B μ d) (high q μ d) h d s m l (s/2+T-2*h*(1-h)) := by
  refine ⟨p.shift_bound a,?_⟩
  linarith only [p.toPeak.pair p.second (fun _ x => p.pair_bound a x)]


end Frankl.QuarterFC
