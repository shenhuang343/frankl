module

public import Frankl.PairOptOne

/-!
# Lower bounds on the last residual interval
-/

@[expose] public section
namespace Frankl.PairOpt
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}

lemma last_arc (p : Admissible x s) (l : 39/64 ≤ x) (h : x ≤ 159/256) :
    41/64 ≤ s := by
  have a := above_half p (by linarith only [l]) (by linarith only [h])
  have b := a.double (by linarith only [l]) (by linarith only [h])
  have c := (b.double (by linarith only [l]) (by linarith only [h])).reflect
  rcases le_total (1-2*(2*(2*x-1))) (1/24) with t|t
  · linarith only [h,x_five c t]
  rcases le_total (1-2*(2*(2*x-1))) (1/12) with u|u
  · linarith only [t,c.before u]
  linarith only [(c.after u (by linarith only [l])).1]

lemma flat_extra (p : Admissible x s) (l : 1/48 ≤ x) (h : x ≤ 1/32) :
    4*x+1/32 ≤ s := by
  have a := p.double (by linarith only [l]) (by linarith only [h])
  have b := a.double (by linarith only [l]) (by linarith only [h])
  have c := b.double (by linarith only [l]) (by linarith only [h])
  have d := c.double (by linarith only [l]) (by linarith only [h])
  linarith only [d.plate (by linarith only [l]) (by linarith only [h])]

lemma tail_extra (p : Admissible x s) (l : 3/160 ≤ x) (h : x ≤ 1/5) :
    2*x+7/100 ≤ s := by
  rcases le_total x (1/48) with a|a
  · linarith only [l,x_six p a]
  rcases le_total x (1/32) with b|b
  · linarith only [a,flat_extra p a b]
  rcases le_total x (3/64) with c|c
  · linarith only [b,between_one p b c]
  rcases le_total x (7/128) with e|e
  · linarith only [c,between_two p c e]
  rcases le_total x (1/12) with g|g
  · linarith only [e,p.before g]
  rcases le_total x (1/6) with r|r
  · linarith only [g,p.tiny r]
  linarith only [h,p.plate r (by linarith only [h])]

lemma two_heavy (l : 39/64 ≤ x) (h : x ≤ 159/256)
    (b : 0 ≤ s) (g : s ≤ 661/1000) (e : moment x s ≤ d*s) : 1/5 ≤ d := by
  by_contra! t
  have a := (moment_mono (u:=x) b g).trans e
  unfold moment at a
  linarith only [a,mul_le_mul_of_nonneg_right t.le b,g,l,h,
    mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h)]

lemma two_strong (l : 39/64 ≤ x) (h : x ≤ 159/256)
    (g : s ≤ 661/1000) (b : 1/5 ≤ d)
    (p : Admissible (x-d) r) (q : Admissible (x+d) y) (e : s = d+(r+y)/2) :
    9/25 < d := by
  by_contra! t
  have a := p.plate (by linarith only [t,l]) (by linarith only [b,h])
  have z := tail_extra q.reflect (by linarith only [h,t]) (by linarith only [l,b])
  linarith only [a,z,e,g,h]


end Frankl.PairOpt
