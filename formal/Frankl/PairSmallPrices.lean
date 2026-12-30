module

public import Frankl.PairMiddleArc

/-!
# Refining the edge estimates between one and two thirty-seconds
-/

@[expose] public section
namespace Frankl.PairLimit
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

lemma four_doubles (p : Admissible x s) (l : 1/32 ≤ x) (h : x ≤ 1/16) :
    Admissible (1-16*x) (16*(s-4*x)) := by
  have a := p.double (by linarith only [l]) (by linarith only [h])
  have b := a.double (by linarith only [l]) (by linarith only [h])
  have c := b.double (by linarith only [l]) (by linarith only [h])
  have d := c.double (by linarith only [l]) (by linarith only [h])
  convert d.reflect using 1 <;> ring

lemma between_one (p : Admissible x s) (l : 1/32 ≤ x) (h : x ≤ 3/64) :
    4*x+1/32 ≤ s := by
  have a := four_doubles p l (by linarith only [h])
  linarith only [a.plate (by linarith only [h]) (by linarith only [l])]

lemma between_two (p : Admissible x s) (l : 3/64 ≤ x) (h : x ≤ 7/128) :
    3*x+5/64 ≤ s := by
  have a := four_doubles p (by linarith only [l]) (by linarith only [h])
  linarith only [step_one a (by linarith only [h]) (by linarith only [l])]

lemma between_three (p : Admissible x s) (l : 7/128 ≤ x) (h : x ≤ 1/16) :
    x+3/16 ≤ s := by
  have a := four_doubles p (by linarith only [l]) h
  linarith only [a.tiny (by linarith only [l])]

lemma flat_high (p : Admissible x s) (l : 0 ≤ x) (h : x ≤ 7/128) :
    (3+x)*180 ≤ 540*(1-x)+1647/10*s := by
  rcases le_total x (1/32) with a|a
  · linarith only [fivefold p a,l]
  rcases le_total x (3/64) with b|b
  · linarith only [between_one p a b,b]
  linarith only [between_two p b h,h]

lemma flat_mid (p : Admissible x s) (l : 0 ≤ x) (h : x ≤ 3/64) :
    (3+x)*180 ≤ 540*(1-x)+1080/7*s := by
  rcases le_total x (1/32) with a|a
  · linarith only [fivefold p a,l]
  linarith only [between_one p a h,h]

end Frankl.PairLimit
