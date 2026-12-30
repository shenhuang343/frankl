module

public import Frankl.PairDoubleMoment
public import Frankl.PairTopProfile

/-!
# A near-full directional imbalance when the total boundary is small
-/

@[expose] public section
namespace Frankl.PairClosure
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

lemma force_large (l : 39/256 ≤ u) (h : u ≤ 79/512) (e : s ≤ 3*u+1/96)
    (n : 0 ≤ s) (g : moment u s ≤ T) (v : T ≤ d*s) : 39/400 ≤ d := by
  have a := (moment_mono (u:=u) n e).trans g
  unfold moment at a
  by_contra! b
  linarith only [a,v,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr l),h,
    mul_le_mul_of_nonneg_right b.le n,e]

lemma above_fourth (p : Admissible x s) (l : 1/4 ≤ x) (h : x ≤ 13/48) :
    4*x-1/2 ≤ s := by
  have e := p.quarter l (by linarith only [h])
  linarith only [e.before (by linarith only [h])]

lemma force_tiny (v : Division u s T d r y) (l : 39/256 ≤ u) (h : u ≤ 79/512)
    (p : Admissible u s) (e : s < 3*u+1/96) (k : 39/400 ≤ d) :
    u-d ≤ 1/128 := by
  by_contra! a
  have b := last_eighth p l h
  have c := v.size
  rcases le_total (u-d) (3/64) with g|g
  · have f := v.lower.small (by linarith only [h,v.bound])
    linarith only [cut_interval v.upper a.le g,c,f,e]
  have f := above_fourth v.lower (by linarith only [b,e,k]) (by linarith only [g,h])
  rcases le_total (u-d) (7/128) with j|j
  · linarith only [between_two v.upper g j,c,f,e,l,j]
  linarith only [small_slope v.upper j (by linarith only [h,k]),c,f,e,k]

lemma second_split (v : Division u s T d r y) (a : u-d ≤ 1/128) :
    d^2+moment (u+d) (2*(s-u)-5*(u-d))/4 ≤ T := by
  have b := x_seven v.upper (by linarith only [a])
  have c := v.squares
  have h := moment_mono (u:=u+d) v.positive (show y ≤ 2*(s-u)-5*(u-d)
    by linarith only [b,v.size])
  linarith only [c,h]

end Frankl.PairClosure
