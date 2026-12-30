module

public import Frankl.PairTopProfile

/-!
# Uniform price estimates for two ranges of omitted proportions
-/

@[expose] public section
namespace Frankl.PairClosure
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

lemma floor_raw (p : Admissible x s) (h : x ≤ 79/256) :
    (3+x)*135 ≤ 540*(1-x)+135*s := by
  linarith only [h,p.small (by linarith only [h])]

lemma floor_mid (p : Admissible x s) (h : x ≤ 23/100) :
    (3+x)*150 ≤ 540*(1-x)+150*s := by
  rcases le_total x (1/6) with a|a
  · linarith only [p.tiny a,a]
  linarith only [p.plate a (by linarith only [h]),h]

lemma floor_wide (p : Admissible x s) (h : x ≤ 95/512) :
    (3+x)*164 ≤ 540*(1-x)+164*s := by
  rcases le_total x (1/6) with a|a
  · linarith only [p.tiny a,a]
  rcases le_total x (59/320) with b|b
  · linarith only [p.plate a (by linarith only [h]),b]
  linarith only [near_three p b h,h]

lemma threshold (p : Admissible x s) (h : x ≤ 39/250) :
    (3+x)*(675/4) ≤ 540*(1-x)+164*s := by
  rcases le_total x (7/48) with a|a
  · linarith only [p.tiny (by linarith only [h]),a]
  linarith only [mid_eighth p a h,h]

lemma affine_wide (p : Admissible x s) (l : 0 ≤ x) (h : x ≤ 45/256) :
    (3+x)*(180-81*x) ≤ 540*(1-x)+164*s := by
  rcases le_total x (1/6) with a|a
  · linarith only [p.tiny a,l,sq_nonneg x]
  linarith only [p.plate a (by linarith only [h]),h,sq_nonneg (45/256-x)]

lemma floor_close (p : Admissible x s) (h : x ≤ 41/256) :
    (3+x)*169 ≤ 540*(1-x)+169*s := by
  linarith only [h,p.tiny (by linarith only [h])]

lemma affine_close (p : Admissible x s) (l : 0 ≤ x) (h : x ≤ 41/256) :
    (3+x)*(180-69*x) ≤ 540*(1-x)+169*s := by
  rcases le_total x (1/12) with a|a
  · linarith only [p.before a,l,sq_nonneg x]
  rcases le_total x (1/8) with b|b
  · linarith only [step_two p (by linarith only [a]) b,b,sq_nonneg (1/8-x)]
  linarith only [p.tiny (by linarith only [h]),b,sq_nonneg (x-1/8)]

end Frankl.PairClosure
