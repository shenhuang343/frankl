module

public import Frankl.PairTight

/-!
# Uniform lower bounds from the auxiliary cuts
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

lemma basic_floor (l : 0 ≤ L) (h : L ≤ 23) (u : b ≤ 1/3)
    (w : (3+b)*L ≤ 75*(1-b)+L/2) : FloorBound b L := by
  intro t s _ v p
  rcases le_total t (1/6) with c|c
  · linarith only [h,mul_le_mul_of_nonneg_left (p.tiny c) l,
      mul_nonneg (show 0 ≤ 75-2*L by linarith only [h]) (sub_nonneg.mpr c)]
  have a := p.plate c (by linarith only [u,v])
  linarith only [w,v,mul_le_mul_of_nonneg_left a l,mul_le_mul_of_nonneg_right v l]

lemma floor20 : FloorBound (23/100) 20 :=
  basic_floor (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma floor22 : FloorBound (201/1000) 22 :=
  basic_floor (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma floor91 : FloorBound (181/1000) (91/4) :=
  basic_floor (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma floor23 : FloorBound (171/1000) 23 :=
  basic_floor (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem floor47 : FloorBound (9/56) (47/2) := by
  intro t s _ h p
  linarith only [h,p.tiny (by linarith only [h])]

lemma steep22 : Steep (1/20) 22 := by
  intro t s l h p
  rcases le_total t (1/32) with a|a
  · linarith only [l,fivefold p a]
  rcases le_total t (3/64) with b|b
  · linarith only [b,between_one p a b]
  linarith only [h,between_two p b (by linarith only [h])]

lemma steep91 : Steep (51/1000) (91/4) := by
  intro t s l h p
  rcases le_total t (1/20) with a|a
  · linarith only [l,steep22 l a p]
  linarith only [h,between_two p (by linarith only [a]) (by linarith only [h])]

lemma steep23 : Steep (27/500) 23 := by
  intro t s l h p
  rcases le_total t (51/1000) with a|a
  · linarith only [l,steep91 l a p]
  linarith only [h,between_two p (by linarith only [a]) (by linarith only [h])]

theorem steep47 : Steep (15/256) (47/2) := by
  intro t s l h p
  rcases le_total t (27/500) with a|a
  · linarith only [l,steep23 l a p]
  rcases le_total t (7/128) with b|b
  · linarith only [b,between_two p (by linarith only [a]) b]
  linarith only [h,small_slope p b h]


end Frankl.PairOpt
