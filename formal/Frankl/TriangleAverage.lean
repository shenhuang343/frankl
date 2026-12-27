module

public import Frankl.TriangleSort

/-!
# Averaging the signed comparison

All three draws use the original law. The auxiliary weights in
the correction are functions of the two fixed endpoints.
-/

@[expose] public section
noncomputable section
namespace Frankl.Triangle.Price
open SignalMean

variable (P : Price)
variable {I J : Type*} [Fintype I] [Fintype J]
  {w : I → ℝ} {d : I → I → ℝ} {y : ℝ}

def positive (d : I → I → ℝ) (i j : I) := P.g (d i j)
def negative (d : I → I → ℝ) (i j : I) := P.n (d i j)

def chargeAt (y : ℝ) (d : I → I → ℝ) (i j k : I) :=
  P.charge y (d i j) (d j k) (d k i)

lemma projected (F : Frame J d P.V) (hw : Law w) (y : ℝ) :
    0 ≤ tri w (fun i j k => P.wedge y (d i j) (d k i) (d j k)) := by
  have h := projected_nonneg F P.hV hw (fun i j => P.z y (d i j))
  have hp : 0 ≤ 2*P.a/P.V := div_nonneg (by linarith only [P.ha]) P.hV.le
  have he (i j k : I) :
      P.wedge y (d i j) (d k i) (d j k) =
        2*P.a/P.V * (P.z y (d i j)*P.z y (d i k)*proj P.V (d i j) (d i k) (d j k)) := by
    rw [symmetric F k i]
    rfl
  simp only [he,tri,SignalMean.mul]
  exact mul_nonneg hp h

lemma expand_mean (hw : Law w) (d : I → I → ℝ) (y : ℝ) :
    tri w (P.chargeAt y d) =
      tri w (fun i j k => P.g (d i j)*(P.g (d j k)+P.g (d k i))) -
      ((2-P.t*P.r)*y*pair w (P.positive d) + P.t*pair w d*y^2) +
      tri w (fun i j k => P.weight y (d i j)*(d j k+d k i-lower P.V P.m (d i j))) -
      (2+P.t*P.r)*y*pair w (P.negative d) +
      tri w (fun i j k => P.wedge y (d i j) (d k i) (d j k)) := by
  unfold chargeAt positive negative
  simp only [tri,charge,edge,R,SignalMean.add,SignalMean.sub,SignalMean.const hw,
    SignalMean.mul,SignalMean.right,pair]

lemma averaged (F : Frame J d P.V) (hw : Law w) (hy : 0 ≤ y)
    (hd : ∀ i j, 0 ≤ d i j) (hl : ∀ i j, d i j < 2*P.m)
    (ht : ∀ i j k, d i j ≤ d j k+d k i) (hmu : P.m ≤ pair w d)
    (tested : P.Tested d y) :
    2*(pair w (P.positive d))^2 ≤
      (2-P.t*P.r)*y*pair w (P.positive d) + P.t*pair w d*y^2 +
      (2+P.t*P.r)*y*pair w (P.negative d) := by
  have ha := tri_zero hw (P.chargeAt y d) (P.all_orders hy hd hl (symmetric F) ht tested)
  have hb := tri_adjacent hw (P.positive d)
    (fun i j => congrArg P.g (symmetric F i j))
  have hc := tri_cross hw (d := d) (a := fun i j => P.weight y (d i j))
    (L := fun i j => lower P.V P.m (d i j))
    (fun i j => P.weight_pos y (hl i j)) (conditional F hw hmu)
  have he := P.projected F hw y
  rw [P.expand_mean hw] at ha
  unfold positive at hb ha ⊢
  linarith only [ha,hb,hc,he]

lemma pair_difference (w : I → ℝ) (d : I → I → ℝ) :
    pair w (P.positive d) - pair w (P.negative d) =
      pair w (fun i j => (d i j)^2)-P.C*pair w d := by
  have he : (fun i j => P.positive d i j-P.negative d i j) =
      fun i j => (d i j)^2-P.C*d i j := by
    funext
    exact P.g_sub_n _
  simpa only [pair,SignalMean.sub,SignalMean.mul] using congrArg (pair w) he

end Frankl.Triangle.Price
