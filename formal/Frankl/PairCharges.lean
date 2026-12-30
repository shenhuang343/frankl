module

public import Frankl.PairSchedules

/-!
# The two clipped affine prices and the additional term on small slices
-/

@[expose] public section
namespace Frankl.PairLimit
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

lemma high_affine (p : Admissible x s) (l : 7/128 ≤ x) (h : x ≤ 93/512) :
    (3+x)*(755/4-160*x) ≤ 540*(1-x)+1647/10*s := by
  rcases le_total x (1/16) with a|a
  · linarith only [between_three p l a,a,sq_nonneg (x-1/16)]
  rcases le_total x (1/8) with b|b
  · linarith only [step_two p a b,a,sq_nonneg (x-1/16)]
  rcases le_total x (1/6) with c|c
  · linarith only [p.tiny c,b,sq_nonneg (x-1/8)]
  linarith only [p.plate c (by linarith only [h]),h,sq_nonneg (x-93/512)]

lemma medium_affine (p : Admissible x s) (l : 3/64 ≤ x) (h : x ≤ 2/9) :
    (3+x)*(375/2-160*x) ≤ 540*(1-x)+1080/7*s := by
  rcases le_total x (7/128) with v|v
  · linarith only [between_two p l v,l,sq_nonneg (x-3/64)]
  rcases le_total x (1/16) with a|a
  · linarith only [between_three p v a,a,sq_nonneg (x-1/16)]
  rcases le_total x (1/8) with b|b
  · linarith only [step_two p a b,a,sq_nonneg (x-1/16)]
  rcases le_total x (1/6) with c|c
  · linarith only [p.tiny c,b,sq_nonneg (x-1/8)]
  linarith only [p.plate c (by linarith only [h]),h,sq_nonneg (x-2/9)]

lemma high_ok (p : Admissible x s) (l : 0 ≤ x) (h : x ≤ 93/512) :
    (3+x)*high x ≤ 540*(1-x)+1647/10*s := by
  have z : 0 ≤ 3+x := by linarith only [l]
  rw [high,mul_max_of_nonneg _ _ z,mul_max_of_nonneg _ _ z,max_le_iff,max_le_iff]
  refine ⟨high_basic p h,?_,?_⟩
  · rcases le_total x (7/128) with a|a
    · exact (mul_le_mul_of_nonneg_left (min_le_left ..) z).trans (flat_high p l a)
    exact (mul_le_mul_of_nonneg_left (min_le_right ..) z).trans (high_affine p a h)
  split
  next a => linarith only [p.tiny a,l,sq_nonneg x]
  next => linarith only [high_basic p h,l]

lemma medium_ok (p : Admissible x s) (l : 0 ≤ x) (h : x ≤ 2/9) :
    (3+x)*medium x ≤ 540*(1-x)+1080/7*s := by
  have z : 0 ≤ 3+x := by linarith only [l]
  rw [medium,mul_max_of_nonneg _ _ z,max_le_iff]
  refine ⟨medium_basic p h,?_⟩
  rcases le_total x (3/64) with a|a
  · exact (mul_le_mul_of_nonneg_left (min_le_left ..) z).trans (flat_mid p l a)
  exact (mul_le_mul_of_nonneg_left (min_le_right ..) z).trans (medium_affine p a h)

end Frankl.PairLimit
