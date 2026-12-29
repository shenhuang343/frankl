module

public import Frankl.FourthRegular

/-!
# Estimates on the remaining directions after a large maximum
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {g q f u L B μ : α → ℝ} {h d e s m l N t a b r x T W J : ℝ}

structure ExtraBounds (V : Finset α) (j : α) (g f u : α → ℝ)
    (h d s m l W : ℝ) : Prop where
  shifts : Series (V.erase j) (fun i => f i-((h-d)/2-f j)) 3 (h-m-1/4-f j)
  twice : dot V g u ≤ d*u j+(s-d)*(3/4-d-2*u j+3*l/2)-(W+2*h*(1-h)-s/2-d*d)/2

lemma ExtraBounds.first (r : ExtraBounds V j g f u h d s m l W) (p : Peak V j g d e s)
    (v : 1*e ≤ s-d) (w : s-d ≤ 2*e) :
    Large h d s m l (f j) (u j) W (dot V g f) (dot V g u) (firstScale d e s) := by
  refine ⟨?_,r.twice⟩
  have a := r.shifts.bound (k:=1) (by decide) (by decide)
  have b := r.shifts.bound (k:=2) (by decide) (by decide)
  have c := p.rest_weight.adjacent (k:=1) (by
    have := card_erase_add_one p.here
    have := p.size
    omega) (by norm_num; linarith only [v]) (by norm_num; linarith only [w]) a b
  norm_num at c
  rw [p.shift_dot f ((h-d)/2-f j)]
  unfold dot firstScale
  linarith only [c]

lemma ExtraBounds.next (r : ExtraBounds V j g f u h d s m l W) (p : Peak V j g d e s)
    (v : 2*e ≤ s-d) (w : s-d ≤ 3*e) :
    Large h d s m l (f j) (u j) W (dot V g f) (dot V g u) (nextScale d e s) := by
  refine ⟨?_,r.twice⟩
  have a := r.shifts.bound (k:=2) (by decide) (by decide)
  have b := r.shifts.bound (k:=3) (by decide) (by decide)
  have c := p.rest_weight.adjacent (k:=2) (by
    have := card_erase_add_one p.here
    have := p.size
    omega) (by norm_num; linarith only [v]) (by norm_num; linarith only [w]) a b
  norm_num at c
  rw [p.shift_dot f ((h-d)/2-f j)]
  unfold dot nextScale
  linarith only [c]

lemma ExtraBounds.last (r : ExtraBounds V j g f u h d s m l W) (p : Peak V j g d e s)
    (v : 3*e ≤ s-d) :
    Large h d s m l (f j) (u j) W (dot V g f) (dot V g u) ((s-d)/7) := by
  refine ⟨?_,r.twice⟩
  have a := r.shifts.bound (k:=3) (by decide) (by decide)
  have c := p.rest_weight.many (k:=3) (by
    have := card_erase_add_one p.here
    have := p.size
    omega) (by decide) (by norm_num; exact v) a
  norm_num at c
  rw [p.shift_dot f ((h-d)/2-f j)]
  unfold dot
  linarith only [c]


end Frankl.QuarterFC
