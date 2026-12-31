module

public import Frankl.PairOptArcs

/-!
# Ruling out zero, one or two fixed directions in the lower interval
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

lemma Deficit.exclude (v : Deficit x s a b z) (l : 0 ≤ b) (h : b/2 ≤ a)
    (c : moment x s ≤ r*s) (k : 0 ≤ r) (p : z ≤ a*t+b*moment x t)
    (m : r*t < moment x t) : False := by
  have e := v.below l h p
  exact m.not_ge ((moment_mono v.pos e.le).trans
    (c.trans (mul_le_mul_of_nonneg_left e.le k)))

lemma no_zero (l : 11/100 ≤ u) (h : u ≤ 7/50)
    (v : Deficit u s (intercept 15 u) 15 (75*u))
    (b : moment u s ≤ (u-1/20)*s) : False := by
  apply v.exclude (t:=(159/50)*u) (by norm_num)
    (by unfold intercept;linarith only [l]) b (by linarith only [l])
  · unfold intercept moment
    linarith only [l,sq_nonneg (u-11/100)]
  unfold moment
  linarith only [l,h,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h)]

lemma no_one (l : 11/100 ≤ u) (h : u ≤ 7/50)
    (v : Deficit (2*u) s (intercept 15 u) (15/2) ((75-122/5)*(2*u)))
    (b : moment (2*u) s ≤ 2*(u-1/20)*s) : False := by
  apply v.exclude (t:=(533/250)*(2*u)) (by norm_num)
    (by unfold intercept;linarith only [l]) b (by linarith only [l])
  · unfold intercept moment
    linarith only [l,sq_nonneg (u-11/100)]
  unfold moment
  linarith only [l,h,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h)]

lemma no_two (l : 11/100 ≤ u) (h : u ≤ 13/100)
    (v : Deficit (4*u) s (intercept 15 u) (15/4) ((75-2*(122/5))*(4*u)))
    (b : moment (4*u) s ≤ 4*(u-1/20)*s) : False := by
  apply v.exclude (t:=(223/200)*(4*u)) (by norm_num)
    (by unfold intercept;linarith only [l]) b (by linarith only [l])
  · unfold intercept moment
    linarith only [l,h,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h)]
  unfold moment
  linarith only [l,h,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h)]


end Frankl.PairOpt
