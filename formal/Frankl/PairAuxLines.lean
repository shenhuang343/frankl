module

public import Frankl.PairAuxFloors

/-!
# Lower bounds for individual weights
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

def LineBound (b L a : ℝ) :=
  ∀ ⦃t s : ℝ⦄, 0 ≤ t → t ≤ b → Admissible t s → (3+t)*(25-a*t) ≤ 75*(1-t)+L*s

lemma line20 : LineBound (23/100) 20 18 := by
  intro t s l h p
  rcases le_total t (1/6) with b|b
  · linarith only [l,p.tiny b,sq_nonneg t]
  linarith only [h,p.plate b (by linarith only [h]),sq_nonneg (t-23/100)]

lemma line22 : LineBound (201/1000) 22 15 := by
  intro t s l h p
  rcases le_total t (1/6) with b|b
  · linarith only [l,p.tiny b,sq_nonneg t]
  linarith only [h,p.plate b (by linarith only [h]),sq_nonneg (t-201/1000)]

lemma line23 : LineBound (171/1000) 23 (21/2) := by
  intro t s l h p
  rcases le_total t (1/6) with b|b
  · linarith only [l,p.tiny b,sq_nonneg t]
  linarith only [h,p.plate b (by linarith only [h]),sq_nonneg (t-171/1000)]

lemma line47 : LineBound (9/56) (47/2) (48/5) := by
  intro t s l h p
  rcases le_total t (1/12) with b|b
  · linarith only [l,p.before b,sq_nonneg t]
  rcases le_total t (1/10) with c|c
  · linarith only [c,(p.after b (by linarith only [c])).1,sq_nonneg t]
  linarith only [c,p.tiny (by linarith only [h]),sq_nonneg (t-1/10)]

lemma Greatest.line (w : Greatest V A f) (l : ∀ j ∈ V, L ≤ f j)
    (r : LineBound b L a) (k : 0 ≤ a) (c : Capped V A b) (i) (hi : i ∈ V) :
    25-a*missed V A i ≤ f i := by
  apply w.raise hi
  intro D d
  have v := d.upper
  have e := mul_le_mul_of_nonneg_left v k
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left e 25) d.denom.le).trans
    ((r d.pos (v.trans (c i hi)) d.profile).trans (add_le_add_right (d.cost l) _))

lemma Greatest.fixed_low (w : Greatest V A f) (l : ∀ j ∈ V, 22 ≤ f j)
    (hi : i ∈ V) (h : missed V A i ≤ 91/1000) : 122/5 ≤ f i := by
  apply w.raise hi
  intro D d
  have e := d.upper.trans h
  rcases le_total (lack (V.erase i) D) (1/12) with b|b
  · linarith only [b,d.cost l,d.profile.before b]
  linarith only [e,d.cost l,(d.profile.after b (by linarith only [e])).1]

lemma Greatest.special (w : Greatest V A f) (l : ∀ j ∈ V, 47/2 ≤ f j)
    (hi : i ∈ V) (h : missed V A i ≤ 7/100) : 497/20 ≤ f i := by
  apply w.raise hi
  intro D d
  have e := d.upper.trans h
  linarith only [e,d.cost l,d.profile.before (by linarith only [e])]


end Frankl.PairOpt
