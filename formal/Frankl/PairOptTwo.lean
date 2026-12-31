module

public import Frankl.PairOptLow

/-!
# The two fixed weights on the interval ending at seven fiftieths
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

lemma above_half (p : Admissible x s) (l : 1/2 ≤ x) (h : x < 1) :
    Admissible (2*x-1) (2*(s-(1-x))) := by
  have b := p.reflect.double (by linarith only [h]) (by linarith only [l])
  convert b.reflect using 1
  ring

lemma two_profile (p : Admissible x s) (l : 13/25 ≤ x) (h : x ≤ 14/25) :
    25*x ≤ 91/4*s := by
  have a := above_half p (by linarith only [l]) (by linarith only [h])
  rcases le_total (2*x-1) (3/64) with b|b
  · linarith only [l,between_one a (by linarith only [l]) b]
  rcases le_total (2*x-1) (7/128) with c|c
  · linarith only [b,between_two a b c]
  rcases le_total (2*x-1) (1/16) with d|d
  · linarith only [d,between_three a c d]
  rcases le_total (2*x-1) (1/12) with e|e
  · linarith only [d,a.before e]
  linarith only [h,(a.after e (by linarith only [h])).1]

lemma Witness.fixed25 (w : Witness V A f D) (p : Support V D U)
    (l : 13/100 ≤ lack V D) : ∀ i ∈ V \ U, 25 ≤ f i := by
  have a := w.capped (show 159/512-lack V D ≤ 181/1000 by linarith only [l])
  intro i hi
  exact (w.weights.ceiling (mem_sdiff.mp hi).1 (w.weights.floor a floor91) steep91
    (by linarith only [l,w.fixed_omissions p hi])).ge

lemma Witness.two_fixed (w : Witness V A f D) (p : Support V D U) (e : #(V \ U) = 2)
    (l : 13/100 ≤ lack V D) : cash U (face₀ U D) f < 25*lack U (face₀ U D) := by
  have g := w.residual_bound p (w.fixed25 p l)
  rw [e] at g
  norm_num at g
  exact g

lemma Witness.low_two (w : Witness V A f D) (p : Support V D U) (e : #(V \ U) = 2)
    (l : 13/100 ≤ lack V D) (h : lack V D ≤ 7/50) : False := by
  have a := w.capped (show 159/512-lack V D ≤ 181/1000 by linarith only [l])
  have v := w.weights.floor a floor91
  have g := p.cut w.cut
  have k := lower_sum g (fun i hi => v i (p.sub hi))
  have b := p.size w.cut
  rw [e] at b
  have r := two_profile g.profile (by linarith only [b,l]) (by linarith only [b,h])
  exact (w.two_fixed p e l).not_ge (r.trans k)


end Frankl.PairOpt
