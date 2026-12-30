module

public import Frankl.PairBaseBounds

/-!
# Keeping the other weights high enough for a clipped affine term
-/

@[expose] public section
namespace Frankl.PairClosure
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

noncomputable def clip (x : ℝ) : ℝ := min 180 (120+240*x)

lemma clip_low (x : ℝ) : clip x ≤ 180 := min_le_left ..
lemma clip_line (x : ℝ) : clip x ≤ 120+240*x := min_le_right ..

lemma clip_start (p : Admissible t s) (l : 0 ≤ t) (h : t ≤ 7/128) :
    (3+t)*clip x ≤ 540*(1-t)+164*s := by
  have b := mul_le_mul_of_nonneg_left (clip_low x) (show 0 ≤ 3+t by linarith only [l])
  rcases le_total t (1/32) with c|c
  · linarith only [b,l,fivefold p c]
  rcases le_total t (3/64) with d|d
  · linarith only [b,d,between_one p c d]
  linarith only [b,h,between_two p d h]

lemma clip_second (p : Admissible t s) (l : 7/128 ≤ t) (h : t ≤ 15/256)
    (a : x+t ≤ 79/128-2*(39/250)) :
    (3+t)*clip x ≤ 540*(1-t)+164*s := by
  have g : 0 ≤ 3+t := by linarith only [l]
  rcases le_total t (883/16000) with e|e
  · linarith only [mul_le_mul_of_nonneg_left (clip_low x) g,e,small_slope p l h]
  have k : clip x ≤ 180+240*(883/16000-t) := by linarith only [clip_line x,a]
  linarith only [mul_le_mul_of_nonneg_left k g,e,small_slope p l h,sq_nonneg (t-883/16000)]

lemma clip_end (p : Admissible t s) (l : 15/256 ≤ t) (h : t ≤ 95/512)
    (a : x+t ≤ 79/128-2*(39/250)) :
    (3+t)*clip x ≤ 540*(1-t)+164*s := by
  have g : 0 ≤ 3+t := by linarith only [l]
  have k : clip x ≤ 180+240*(883/16000-t) := by linarith only [clip_line x,a]
  have b := mul_le_mul_of_nonneg_left k g
  rcases le_total t (1/16) with e|e
  · linarith only [b,l,small_flat p l e,sq_nonneg (t-15/256)]
  rcases le_total t (1/8) with m|m
  · linarith only [b,e,step_two p e m,sq_nonneg (t-1/16)]
  rcases le_total t (1/6) with f|f
  · linarith only [b,m,p.tiny f,sq_nonneg (t-1/8)]
  linarith only [b,f,p.plate f (by linarith only [h]),sq_nonneg (t-1/6)]

lemma normal_clip (p : Admissible t s) (l : 0 ≤ t) (h : t ≤ 95/512)
    (a : x+t ≤ 79/128-2*(39/250)) :
    (3+t)*clip x ≤ 540*(1-t)+164*s := by
  rcases le_total t (7/128) with e|e
  · exact clip_start p l e
  rcases le_total t (15/256) with c|c
  · exact clip_second p e c a
  exact clip_end p c h a

lemma raised_clip (p : Admissible t s) (l : 0 ≤ t) (h : t ≤ 95/512)
    (a : x+t ≤ 79/256) :
    (3+t)*clip x ≤ 540*(1-t)+675/4*s := by
  rcases le_total t (7/128) with e|e
  · linarith only [clip_start (x:=x) p l e,p.unit (by linarith only [h]),l]
  have g : 0 ≤ 3+t := by linarith only [l]
  rcases le_total t (15/256) with c|c
  · linarith only [mul_le_mul_of_nonneg_left (clip_low x) g,c,small_slope p e c]
  have k : clip x ≤ 180+240*(15/256-t) := by linarith only [clip_line x,a]
  have b := mul_le_mul_of_nonneg_left k g
  have z : 1/4 ≤ s := by
    rcases le_total t (1/16) with d|d
    · exact small_flat p c d
    rcases le_total t (1/8) with m|m
    · linarith only [d,step_two p d m]
    rcases le_total t (1/6) with f|f
    · linarith only [m,p.tiny f]
    linarith only [p.plate f (by linarith only [h])]
  linarith only [b,z,c,sq_nonneg (t-15/256)]

end Frankl.PairClosure
