module

public import Frankl.PairGridBound

/-!
# Lower bounds on the edge profile close to two dyadic densities
-/

@[expose] public section
namespace Frankl.PairGrid
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}

lemma fivefold (p : Admissible x s) (h : x ≤ 1/32) : 5*x ≤ s := by
  rcases le_or_gt x 0 with e|e
  · linarith only [p.unit (by linarith only [e]),e]
  have g := (p.double e (by linarith only [h])).double (by linarith only [e]) (by linarith only [h])
  linarith only [g.tiny (by linarith only [h])]

lemma above_quarter (p : Admissible x s) (l : 1/4 ≤ x) (h : x ≤ 9/32) :
    3*x-1/4 ≤ s := by
  have g := p.quarter l (by linarith only [h])
  linarith only [g.tiny (by linarith only [h])]

lemma above_eighth (p : Admissible x s) (l : 1/8 ≤ x) (h : x ≤ 9/64) :
    4*x-1/8 ≤ s := by
  have g := p.double (by linarith only [l]) (by linarith only [h])
  linarith only [above_quarter g (by linarith only [l]) (by linarith only [h])]

lemma step_three (p : Admissible x s) (l : 1/32 ≤ x) (h : x ≤ 1/16) :
    3*x+1/16 ≤ s := by
  have g := p.double (by linarith only [l]) (by linarith only [h])
  have f := g.double (by linarith only [l]) (by linarith only [h])
  have e := f.double (by linarith only [l]) (by linarith only [h])
  linarith only [e.plate (by linarith only [l]) (by linarith only [h])]

lemma step_two (p : Admissible x s) (l : 1/16 ≤ x) (h : x ≤ 1/8) :
    2*x+1/8 ≤ s := by
  have g := p.double (by linarith only [l]) (by linarith only [h])
  have f := g.double (by linarith only [l]) (by linarith only [h])
  linarith only [f.plate (by linarith only [l]) (by linarith only [h])]

lemma step_one (p : Admissible x s) (l : 1/8 ≤ x) (h : x ≤ 1/4) :
    x+1/4 ≤ s := by
  have g := p.double (by linarith only [l]) (by linarith only [h])
  linarith only [g.plate (by linarith only [l]) (by linarith only [h])]

end Frankl.PairGrid
