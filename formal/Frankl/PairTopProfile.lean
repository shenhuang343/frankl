module

public import Frankl.PairTinyCuts

/-!
# Bounds at the last few changes of slope
-/

@[expose] public section
namespace Frankl.PairClosure
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

lemma scale_eight (p : Admissible x s) (l : 1/8 ≤ x) (h : x ≤ 1/6) :
    Admissible (8*x-1) (8*(s-x)-2) := by
  have b := p.double (by linarith only [l]) (by linarith only [h])
  have a := b.quarter (by linarith only [l]) (by linarith only [h])
  convert a using 1 <;> ring

lemma first_eighth (p : Admissible x s) (l : 1/8 ≤ x) (h : x ≤ 17/128) :
    5*x-1/4 ≤ s := by
  have a := scale_eight p l (by linarith only [h])
  linarith only [a.before (by linarith only [h])]

lemma next_eighth (p : Admissible x s) (l : 17/128 ≤ x) (h : x ≤ 9/64) :
    3*x+1/64 ≤ s := by
  have a := scale_eight p (by linarith only [l]) (by linarith only [h])
  linarith only [step_two a (by linarith only [l]) (by linarith only [h])]

lemma last_eighth (p : Admissible x s) (l : 39/256 ≤ x) (h : x ≤ 79/512) :
    x+81/256 ≤ s := by
  have a := scale_eight p (by linarith only [l]) (by linarith only [h])
  have b := a.double (by linarith only [l]) (by linarith only [h])
  have e := (b.double (by linarith only [l]) (by linarith only [h])).reflect
  linarith only [step_two e (by linarith only [h]) (by linarith only [l])]

lemma mid_eighth (p : Admissible x s) (l : 7/48 ≤ x) (h : x ≤ 39/250) :
    x+5/16 ≤ s := by
  have a := scale_eight p (by linarith only [l]) (by linarith only [h])
  linarith only [a.plate (by linarith only [l]) (by linarith only [h])]

lemma before_eighth (p : Admissible x s) (l : 15/128 ≤ x) (h : x ≤ 1/8) :
    1/2-x ≤ s := by
  have a := p.double (by linarith only [l]) (by linarith only [h])
  have b := a.double (by linarith only [l]) (by linarith only [h])
  have e := (b.double (by linarith only [l]) (by linarith only [h])).reflect
  linarith only [e.before (by linarith only [l])]

lemma near_three (p : Admissible x s) (l : 59/320 ≤ x) (h : x ≤ 95/512) :
    7/8-2*x ≤ s := by
  have a := p.double (by linarith only [l]) (by linarith only [h])
  have b := (a.double (by linarith only [l]) (by linarith only [h])).reflect
  have e := b.quarter (by linarith only [h]) (by linarith only [l])
  linarith only [e.before (by linarith only [l])]

end Frankl.PairClosure
