module

public import Frankl.FourthFaces

/-!
# A piecewise quadratic bound for the boundary and squared directions
-/

@[expose] public section
namespace Frankl.PairFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}

noncomputable def start (x : ℝ) := 37*x/8 - 4*x^2
noncomputable def mid (x : ℝ) := 5/16 + 3*x/2 + x^2
noncomputable def finish (x : ℝ) := 5/8 + x/2
noncomputable def arc (x : ℝ) := min (start x) (min (mid x) (finish x))
noncomputable def curve (x : ℝ) := arc (min x (1-x))

lemma reflect (x : ℝ) : curve (1-x) = curve x := by
  rw [curve,curve,sub_sub_cancel,min_comm]

lemma left (h : x ≤ 1/2) : curve x = arc x := by
  rw [curve,min_eq_left (by linarith only [h])]

lemma small (a : 0 ≤ x) (b : x ≤ 1/8) : curve x = start x := by
  rw [left (by linarith only [b]),arc,min_eq_left]
  have m : start x ≤ mid x := by
    unfold start mid
    linarith only [mul_nonneg (show 0 ≤ 1/8-x by linarith only [b])
      (show 0 ≤ 1/2-x by linarith only [b])]
  have v : mid x ≤ finish x := by
    unfold mid finish
    linarith only [mul_nonneg (show 0 ≤ 1/4-x by linarith only [b])
      (show 0 ≤ x+5/4 by linarith only [a])]
  exact le_min m (m.trans v)

lemma medium (a : 1/8 ≤ x) (b : x ≤ 1/4) : curve x = mid x := by
  have m : mid x ≤ start x := by
    unfold mid start
    linarith only [mul_nonneg (show 0 ≤ x-1/8 by linarith only [a])
      (show 0 ≤ 1/2-x by linarith only [b])]
  have v : mid x ≤ finish x := by
    unfold mid finish
    linarith only [mul_nonneg (show 0 ≤ 1/4-x by linarith only [b])
      (show 0 ≤ x+5/4 by linarith only [a])]
  rw [left (by linarith only [b]),arc,min_eq_left v,min_eq_right m]

lemma large (a : 1/4 ≤ x) (b : x ≤ 1/2) : curve x = finish x := by
  have m : mid x ≤ start x := by
    unfold mid start
    linarith only [mul_nonneg (show 0 ≤ x-1/8 by linarith only [a])
      (show 0 ≤ 1/2-x by linarith only [b])]
  have v : finish x ≤ mid x := by
    unfold mid finish
    linarith only [mul_nonneg (show 0 ≤ x-1/4 by linarith only [a])
      (show 0 ≤ x+5/4 by linarith only [a])]
  rw [left b,arc,min_eq_right v,min_eq_right (v.trans m)]

lemma ceiling (x : ℝ) : curve x ≤ start x ∧ curve x ≤ mid x ∧ curve x ≤ finish x := by
  have w (z : ℝ) : arc z ≤ start z ∧ arc z ≤ mid z ∧ arc z ≤ finish z :=
    ⟨min_le_left ..,(min_le_right ..).trans (min_le_left ..),
      (min_le_right ..).trans (min_le_right ..)⟩
  rcases le_total x (1/2) with h|h
  · rw [left h]
    exact w x
  rw [← reflect x,left (by linarith only [h])]
  obtain ⟨a,b,c⟩ := w (1-x)
  exact ⟨a.trans (by unfold start;linarith only [h]),b.trans (by unfold mid;linarith only [h]),
    c.trans (by unfold finish;linarith only [h])⟩

lemma support_left (a : 0 ≤ x) (b : x ≤ 1/2) :
    ∃ t : ℝ, ∀ y, curve y ≤ curve x + t*(y-x) + (y-x)^2 := by
  rcases le_total x (1/8) with h|h
  · refine ⟨37/8-8*x,fun y => (ceiling y).1.trans ?_⟩
    rw [small a h]
    unfold start
    linarith only [sq_nonneg (y-x)]
  rcases le_total x (1/4) with h'|h'
  · refine ⟨3/2+2*x,fun y => (ceiling y).2.1.trans ?_⟩
    rw [medium h h']
    unfold mid
    exact le_of_eq (by ring)
  refine ⟨1/2,fun y => (ceiling y).2.2.trans ?_⟩
  rw [large h' b]
  unfold finish
  linarith only [sq_nonneg (y-x)]

theorem support (a : 0 ≤ x) (b : x ≤ 1) :
    ∃ t : ℝ, ∀ y, curve y ≤ curve x + t*(y-x) + (y-x)^2 := by
  rcases le_total x (1/2) with h|h
  · exact support_left a h
  obtain ⟨t,w⟩ := support_left (x:=1-x) (by linarith only [b]) (by linarith only [h])
  refine ⟨-t,fun y => ?_⟩
  have e := w (1-y)
  rw [reflect,reflect] at e
  linarith only [e]

end Frankl.PairFC
