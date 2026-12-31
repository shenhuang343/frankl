module

public import Frankl.PairOptLower

/-!
# At least one direction must be fixed in the upper interval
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

lemma high_zero (l : 39/256 ≤ u) (h : u ≤ 159/1024)
    (v : Deficit u s (intercept (48/5) u) (48/5) (75*u))
    (b : moment u s ≤ (u-15/256)*s) : False := by
  apply v.exclude (t:=3*u+43/4000) (by norm_num)
    (by unfold intercept;linarith only [l]) b (by linarith only [l])
  · unfold intercept moment
    linarith only [l,sq_nonneg (u-39/256)]
  unfold moment
  linarith only [l,h,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h)]

lemma high_one (l : 39/256 ≤ u) (h : u ≤ 159/1024)
    (v : Deficit (2*u) s (intercept (48/5) u) ((48/5)/2) (50*(2*u))) :
    s < 4*u+2/125 := by
  apply v.below (by norm_num) (by unfold intercept;linarith only [l])
  unfold intercept moment
  linarith only [l,h,sq_nonneg (u-159/1024),mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h)]

lemma Witness.cap47 (w : Witness V A f D) (h : 39/256 ≤ lack V D) : Capped V A (9/56) :=
  w.capped (by linarith only [h])

lemma Witness.min47 (w : Witness V A f D) (h : 39/256 ≤ lack V D) :
    ∀ i ∈ V, 47/2 ≤ f i := w.weights.floor (w.cap47 h) floor47

theorem Witness.high_zero (w : Witness V A f D) (p : Support V D U)
    (e : #(V \ U) = 0) (h : 39/256 ≤ lack V D) : False := by
  have g := w.smaller p e floor47 line47 (by norm_num) (w.cap47 h) (by norm_num)
    (w.fixed25 p (by linarith only [h])) (by push_cast; linarith only [w.upper])
  have b := w.rest_bound p e (w.min47 h) steep47
  norm_num at g b
  exact PairOpt.high_zero h w.upper g b

lemma Witness.high_one_bound (w : Witness V A f D) (p : Support V D U)
    (e : #(V \ U) = 1) (h : 39/256 ≤ lack V D) :
    rim U (face₀ U D) < 4*lack V D+2/125 := by
  have g := w.smaller p e floor47 line47 (by norm_num) (w.cap47 h) (by norm_num)
    (w.fixed25 p (by linarith only [h])) (by push_cast; linarith only [w.upper])
  apply high_one h w.upper
  norm_num at g ⊢
  exact g


end Frankl.PairOpt
