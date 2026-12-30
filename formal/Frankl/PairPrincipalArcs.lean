module

public import Frankl.PairMomentCost

/-!
# Intermediate intervals for the principal test
-/

@[expose] public section
namespace Frankl.PairClosure
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

lemma moderate_bill (p : Admissible u s) (h : u ≤ 63/512)
    (v : moment u s ≤ T) (a : 135*s ≤ x) (b : (1105/8+160*u)*s+160*T ≤ x) :
    540*u ≤ x := by
  by_cases z : 4*u ≤ s
  · linarith only [a,z]
  have t : 1/12 ≤ u := le_of_not_ge (fun k => z (p.before k))
  have q : s ≤ 1 := by linarith only [z,h]
  have k : 160/2 ≤ 1105/8+160*u := by linarith only [t]
  rcases le_total u (15/128) with e|e
  · apply pay_line (extra_quarter p t (by linarith only [h])) q v (by norm_num) k b
    unfold moment
    linarith only [e,mul_nonneg (sub_nonneg.mpr e) (show 0 ≤ u by linarith only [t])]
  apply pay_line (before_eighth p e (by linarith only [h])) q v (by norm_num) k b
  unfold moment
  linarith only [h,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ u by linarith only [t])]

lemma over_bill (p : Admissible u s) (l : 17/128 ≤ u) (h : u ≤ 19/128)
    (v : moment u s ≤ T) (a : 135*s ≤ x) (b : (180-81*(79/256-u))*s+81*T ≤ x) :
    540*u ≤ x := by
  by_cases z : 4*u ≤ s
  · linarith only [a,z]
  have q : s ≤ 1 := by linarith only [z,h]
  have k : 81/2 ≤ 180-81*(79/256-u) := by linarith only [l]
  rcases le_total u (9/64) with e|e
  · apply pay_line (next_eighth p l e) q v (by norm_num) k b
    unfold moment
    linarith only [l,sq_nonneg (u-17/128)]
  apply pay_line (last_line p e (by linarith only [h])) q v (by norm_num) k b
  unfold moment
  linarith only [h,sq_nonneg (19/128-u)]

lemma either_bill (l : 19/128 ≤ u) (h : u ≤ 79/512)
    (v : moment u s ≤ T) (a : 135*s ≤ x) (b : (180-69*(79/256-u))*s+69*T ≤ x)
    (c : (u ≤ 39/256 ∧ 8*u/3+1/16 ≤ s) ∨ (39/256 ≤ u ∧ 3*u+1/96 ≤ s)) :
    540*u ≤ x := by
  by_cases z : 4*u ≤ s
  · linarith only [a,z]
  have q : s ≤ 1 := by linarith only [z,h]
  have k : 69/2 ≤ 180-69*(79/256-u) := by linarith only [l]
  rcases c with ⟨e,m⟩|⟨e,m⟩
  · apply pay_line m q v (by norm_num) k b
    unfold moment
    linarith only [e,sq_nonneg (39/256-u)]
  apply pay_line m q v (by norm_num) k b
  unfold moment
  linarith only [e,sq_nonneg (u-39/256)]

end Frankl.PairClosure
