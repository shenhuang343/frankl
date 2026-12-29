module

public import Frankl.FourthBounds

/-!
# Choosing the contribution of a direction whose price is capped
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {g q f u L B μ : α → ℝ} {h d e s m l N t a b r x T W J : ℝ}

noncomputable def down (j : α) (g q L B μ : α → ℝ) (d : ℝ) (i : α) :=
  if q i = 1 then if 1/3 ≤ d then g i - 3/8 else g i - 1/2
  else min (if i = j then L i else B i) (g i - μ i)

noncomputable def high (q μ : α → ℝ) (d : ℝ) (i : α) :=
  if q i = 1 then if 1/3 ≤ d then -(1/8:ℝ) else 0 else μ i

variable (p : Failure V j g q L B μ h d e s T x m l)
include p

lemma Failure.price (hi : i ∈ V) :
    1/2+g i-down j g q L B μ d i-high q μ d i ≤ q i := by
  unfold down high
  by_cases w : q i = 1
  · rw [ite_eq_left w,ite_eq_left w,w]
    split <;> linarith
  rw [ite_eq_right w,ite_eq_right w]
  have v : B i ≤ if i = j then L i else B i := by
    split
    · exact p.rebate _ hi
    exact le_rfl
  rcases le_total (if i = j then L i else B i) (g i - μ i) with z|z
  · rw [min_eq_left z]
    linarith only [v,p.cost i hi w]
  rw [min_eq_right z]
  linarith only [p.floor i hi]

lemma Failure.regular_change (hi : i ∈ V) :
    down j g q L B μ d i ≤ L i ∨ down j g q L B μ d i ≤ -(1/6) := by
  unfold down
  by_cases w : q i = 1
  · right
    rw [ite_eq_left w]
    split
    next e =>
      have v : i ≠ j := fun t => p.no_cap e (t ▸ w)
      linarith only [p.pairwise _ (mem_erase.mpr ⟨v,hi⟩),e]
    next e => linarith only [e,p.largest i hi]
  left
  rw [ite_eq_right w]
  refine le_trans (min_le_left ..) ?_
  split
  · exact le_rfl
  exact p.rebate _ hi

theorem Failure.regular : Regular V (down j g q L B μ d) h m := by
  refine ⟨p.series.regular p.rich (by ring) p.mass (fun _ x => p.regular_change x),
    ?_,p.rich,p.small⟩
  intro i hi
  rcases p.regular_change hi with t|t
  · exact t.trans (p.mass i hi)
  linarith only [t,p.small]

lemma Failure.own_low :
    -(1/2) ≤ down j g q L B μ d j := by
  unfold down
  by_cases w : q j = 1
  · rw [ite_eq_left w,ite_eq_right (fun a => p.no_cap a w),p.head]
    linarith only [p.drange.1]
  rw [ite_eq_right w,ite_eq_left rfl,p.head]
  exact le_min p.lower (by linarith only [p.mu,p.rich,p.range_h.2,p.drange.1])

lemma Failure.own_high :
    -(1/2) ≤ high q μ d j ∧ high q μ d j ≤ m ∧ high q μ d j ≤ l+(h-d)/2 ∧
    0 ≤ d-high q μ d j-down j g q L B μ d j := by
  unfold down high
  by_cases w : q j = 1
  · simp only [ite_eq_left w,ite_eq_right (fun a => p.no_cap a w),p.head]
    exact ⟨by norm_num,by linarith only [p.ml,p.left],
      by linarith only [p.left,p.drange.2.1],by linarith⟩
  rw [ite_eq_right w,ite_eq_left rfl,p.head,ite_eq_right w]
  exact ⟨p.below,p.mu,p.above,sub_nonneg.mpr (min_le_right ..)⟩


end Frankl.QuarterFC
