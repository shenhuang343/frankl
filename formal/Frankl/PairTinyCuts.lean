module

public import Frankl.PairReflection

/-!
# Edge estimates below a sixteenth
-/

@[expose] public section
namespace Frankl.PairClosure
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

lemma x_five (p : Admissible x s) (h : x ≤ 1/24) : 5*x ≤ s := by
  rcases le_or_gt x 0 with e|e
  · linarith only [p.unit (by linarith only [e]),e]
  have a := p.double e (by linarith only [h])
  linarith only [a.before (by linarith only [h])]

lemma x_six (p : Admissible x s) (h : x ≤ 1/48) : 6*x ≤ s := by
  rcases le_or_gt x 0 with e|e
  · linarith only [p.unit (by linarith only [e]),e]
  have a := p.double e (by linarith only [h])
  linarith only [x_five a (by linarith only [h])]

lemma x_seven (p : Admissible x s) (h : x ≤ 1/96) : 7*x ≤ s := by
  rcases le_or_gt x 0 with e|e
  · linarith only [p.unit (by linarith only [e]),e]
  have a := p.double e (by linarith only [h])
  linarith only [x_six a (by linarith only [h])]

lemma cut_interval (p : Admissible x s) (l : 1/128 ≤ x) (h : x ≤ 3/64) :
    4*x+1/48 ≤ s := by
  rcases le_total x (1/96) with a|a
  · linarith only [x_seven p a,l]
  rcases le_total x (1/48) with b|b
  · linarith only [x_six p b,a]
  rcases le_total x (1/32) with c|c
  · linarith only [x_five p (by linarith only [c]),b]
  linarith only [between_one p c h]

lemma small_slope (p : Admissible x s) (l : 7/128 ≤ x) (h : x ≤ 15/256) :
    2*x+17/128 ≤ s := by
  have a := four_doubles p (by linarith only [l]) (by linarith only [h])
  linarith only [step_two a (by linarith only [h]) (by linarith only [l])]

lemma small_flat (p : Admissible x s) (l : 15/256 ≤ x) (h : x ≤ 1/16) :
    1/4 ≤ s := by
  have a := four_doubles p (by linarith only [l]) h
  linarith only [a.before (by linarith only [l])]

end Frankl.PairClosure
