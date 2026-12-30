module

public import Frankl.PairSmallPrices

/-!
# Checking three schedules of prices against all allowed missing fractions
-/

@[expose] public section
namespace Frankl.PairLimit
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

noncomputable def high (x : ℝ) :=
  max (1647/10) (max (min 180 (755/4-160*x)) (if x ≤ 1/6 then 180-378/5*x else 0))

noncomputable def medium (x : ℝ) :=
  max (1080/7) (min 180 (375/2-160*x))

lemma high_min (x : ℝ) : 1647/10 ≤ high x := le_max_left ..
lemma medium_min (x : ℝ) : 1080/7 ≤ medium x := le_max_left ..

lemma high_max (l : 0 ≤ x) : high x ≤ 180 := by
  refine max_le (by norm_num) (max_le (min_le_left ..) ?_)
  split <;> linarith only [l]

lemma medium_max (x : ℝ) : medium x ≤ 180 := max_le (by norm_num) (min_le_left ..)

lemma high_lower (x : ℝ) : min 180 (755/4-160*x) ≤ high x :=
  le_max_of_le_right (le_max_left ..)

lemma high_slope (h : x ≤ 1/6) : 180-378/5*x ≤ high x := by
  rw [high,ite_eq_left h]
  exact le_max_of_le_right (le_max_right ..)

lemma medium_lower (x : ℝ) : min 180 (375/2-160*x) ≤ medium x := le_max_right ..

lemma high_mono (a : x ≤ y) : high y ≤ high x := by
  refine max_le_max le_rfl (max_le_max (min_le_min le_rfl (by linarith only [a])) ?_)
  split <;> split <;> linarith

lemma medium_mono (a : x ≤ y) : medium y ≤ medium x :=
  max_le_max le_rfl (min_le_min le_rfl (by linarith only [a]))

lemma high_basic (p : Admissible x s) (h : x ≤ 93/512) :
    (3+x)*(1647/10) ≤ 540*(1-x)+1647/10*s := by
  rcases le_total x (1/6) with a|a
  · linarith only [a,p.tiny a]
  linarith only [h,p.plate a (by linarith only [h])]

lemma medium_basic (p : Admissible x s) (h : x ≤ 2/9) :
    (3+x)*(1080/7) ≤ 540*(1-x)+1080/7*s := by
  rcases le_total x (1/6) with a|a
  · linarith only [a,p.tiny a]
  linarith only [h,p.plate a (by linarith only [h])]

lemma low_basic (p : Admissible x s) (h : x ≤ 39/128) :
    (3+x)*135 ≤ 540*(1-x)+135*s := by
  linarith only [p.small (by linarith only [h]),h]

end Frankl.PairLimit
