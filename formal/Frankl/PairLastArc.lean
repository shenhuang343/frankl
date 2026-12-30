module

public import Frankl.PairFiftyFive

/-!
# The last interval of the normalized boundary inequality
-/

@[expose] public section
namespace Frankl.PairLimit
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

lemma ninth_line (p : Admissible x s) (l : 1/8 ≤ x) (h : x ≤ 7/32) :
    5*x/3+1/6 ≤ s := by
  rcases le_total x (1/6) with a|a
  · linarith only [p.tiny a,l]
  have b := p.double (by linarith only [l]) (by linarith only [h])
  have c := (b.double (by linarith only [l]) (by linarith only [h])).reflect
  rcases le_total (1-2*(2*x)) (1/6) with d|d
  · linarith only [c.tiny d,h]
  linarith only [c.plate d (by linarith only [l]),l]

lemma last_line (p : Admissible x s) (l : 9/64 ≤ x) (h : x ≤ 39/256) :
    8*x/3+1/16 ≤ s := by
  have a := p.double (by linarith only [l]) (by linarith only [h])
  have b := a.quarter (by linarith only [l]) (by linarith only [h])
  linarith only [ninth_line b (by linarith only [l]) (by linarith only [h])]

lemma reflection (a : A ⊆ V.powerset) (r : Rising V A) :
    5*(1-QuarterFC.level V A)*QuarterFC.level V A ≤ rim V A + 4*square V A := by
  rcases V.eq_empty_or_nonempty with z|⟨i,hi⟩
  · subst V
    rcases EdgeStability.tiny a with rfl|rfl <;>
      norm_num [QuarterFC.level,rim,square,FinerFC.total,second]
  unfold QuarterFC.level rim square
  field_simp
  linarith only [reflected_bound a r hi,sq_nonneg (mark i A)]

lemma large_bill (p : Admissible u s) (l : 9/64 ≤ u) (h : u ≤ 39/256)
    (a : 5*u*(1-u) ≤ s+4*T)
    (b : (180-378/5*(39/128-u))*s+378/5*T ≤ x) : 540*u ≤ x := by
  have w : 0 ≤ 180-378/5*(39/128-u)-378/20 := by linarith only [l]
  have c := mul_le_mul_of_nonneg_left (last_line p l h) w
  linarith only [a,b,c,h,sq_nonneg (39/256-u)]

end Frankl.PairLimit
