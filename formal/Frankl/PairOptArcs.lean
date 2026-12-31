module

public import Frankl.PairResidual

/-!
# Intervals settled on the full cube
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

lemma low_margin (l : 1/12 ≤ u) (h : u ≤ 11/100) :
    75*u ≤ intercept 18 u*(u+1/4)+18*moment u (u+1/4) := by
  unfold intercept moment
  linarith only [l,h,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h)]

theorem Witness.mid (w : Witness V A f D) : 11/100 < lack V D := by
  by_contra! h
  have g := w.deficit floor20 line20 (by norm_num) (by linarith only [w.low])
  have k : 18/2 ≤ intercept 18 (lack V D) := by
    unfold intercept
    linarith only [w.low]
  exact (g.below (by norm_num) k (low_margin w.low.le h)).not_ge
    (extra_quarter w.cut.profile w.low.le (by linarith only [h]))

lemma first_margin (l : 7/50 ≤ u) :
    75*u ≤ intercept (21/2) u*(3*u+1/64)+(21/2)*moment u (3*u+1/64) := by
  unfold intercept moment
  linarith only [l,sq_nonneg (u-7/50)]

lemma second_margin (h : u ≤ 3/20) :
    75*u ≤ intercept (21/2) u*(8*u/3+1/16)+(21/2)*moment u (8*u/3+1/16) := by
  unfold intercept moment
  linarith only [h,sq_nonneg (u-3/20)]

lemma third_margin (h : u ≤ 39/256) :
    75*u ≤ intercept (48/5) u*(8*u/3+1/16)+(48/5)*moment u (8*u/3+1/16) := by
  unfold intercept moment
  linarith only [h,sq_nonneg (u-39/256)]

lemma Witness.no_middle (w : Witness V A f D) (l : 7/50 ≤ lack V D)
    (h : lack V D ≤ 3/20) : False := by
  have g := w.deficit floor23 line23 (by norm_num) (by linarith only [l])
  have k : (21/2)/2 ≤ intercept (21/2) (lack V D) := by
    unfold intercept
    linarith only [l]
  rcases le_total (lack V D) (9/64) with t|t
  · exact (g.below (by norm_num) k (first_margin l)).not_ge
      (next_eighth w.cut.profile (by linarith only [l]) t)
  exact (g.below (by norm_num) k (second_margin h)).not_ge
    (last_line w.cut.profile t (by linarith only [h]))

theorem Witness.either (w : Witness V A f D) : lack V D ≤ 7/50 ∨ 39/256 ≤ lack V D := by
  by_cases a : lack V D ≤ 7/50
  · exact .inl a
  right
  by_contra! h
  rcases le_total (lack V D) (3/20) with c|c
  · exact w.no_middle (le_of_not_ge a) c
  have g := w.deficit floor47 line47 (by norm_num) (by linarith only [c])
  have k : (48/5)/2 ≤ intercept (48/5) (lack V D) := by
    unfold intercept
    linarith only [c]
  exact (g.below (by norm_num) k (third_margin h.le)).not_ge
    (last_line w.cut.profile (by linarith only [c]) h.le)


end Frankl.PairOpt
