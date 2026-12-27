module

public import Frankl.TriangleFrame

/-!
# A conditional estimate at fixed endpoints

The third column is drawn with replacement. No independence between
coordinates of a random row is needed.
-/

@[expose] public section
noncomputable section
namespace Frankl.Triangle
open SignalMean Real

variable {I J : Type*} [Fintype I] [Fintype J]
  {w : I → ℝ} {d : I → I → ℝ} {V m : ℝ}

lemma cauchy {b : J → ℝ} (hb : ∀ a, 0 ≤ b a) (f g : J → ℝ) :
    (E b (fun a => f a*g a))^2 ≤
      E b (fun a => (f a)^2) * E b (fun a => (g a)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a => √(b a)*f a) (fun a => √(b a)*g a)
  have e (a : J) : √(b a)*f a * (√(b a)*g a) = b a * (f a*g a) := by
    rw [mul_mul_mul_comm,← pow_two,sq_sqrt (hb a)]
  simpa only [e,mul_pow,sq_sqrt (hb _),E] using h

def avg (w : I → ℝ) (z : I → J → ℝ) (a : J) := E w (fun i => z i a)

lemma square_avg (F : Frame J d V) (hw : Law w) :
    E F.b (fun a => (avg w F.z a)^2) = V-pair w d := by
  have h : pair w (fun i j => E F.b (fun a => F.z i a * F.z j a)) =
      E F.b (fun a => (avg w F.z a)^2) := by
    unfold pair avg
    simp_rw [commute w F.b]
    simp only [SignalMean.mul,SignalMean.right,pow_two]
  rw [← h]
  simp only [pair,F.prod,SignalMean.sub,SignalMean.const hw]

omit [Fintype I] in
lemma square_ends (F : Frame J d V) (i j : I) :
    E F.b (fun a => (F.z i a+F.z j a)^2) = 4*V-2*d i j := by
  have he : (fun a => (F.z i a+F.z j a)^2) =
      fun a => F.z i a*F.z i a + 2*(F.z i a*F.z j a) + F.z j a*F.z j a := by
    funext
    ring
  rw [he,SignalMean.add,SignalMean.add,SignalMean.mul,
    F.prod,F.prod,F.prod,F.diag,F.diag]
  ring

lemma mixed_avg (F : Frame J d V) (hw : Law w) (i j : I) :
    E F.b (fun a => (F.z i a+F.z j a) * avg w F.z a) =
      2*V-E w (fun k => d j k + d k i) := by
  simp only [avg,← SignalMean.mul w]
  rw [commute]
  simp only [add_mul,SignalMean.add,F.prod,SignalMean.sub,SignalMean.const hw]
  have hs : (fun k => d k i) = d i := by funext; exact symmetric F _ _
  rw [hs]
  ring

def lower (V m D : ℝ) := 2*V - √((4*V-2*D)*(V-m))

lemma gap_pos {D : ℝ} (hm : m < V) (hD : D < 2*m) : D < lower V m D := by
  have ha : 0 < 2*V-D := by linarith
  have hr : √((4*V-2*D)*(V-m)) < 2*V-D := by
    rw [sqrt_lt (mul_nonneg (by linarith) (sub_nonneg.mpr hm.le)) ha.le]
    linarith only [mul_pos ha (sub_pos.mpr hD)]
  unfold lower
  linarith

lemma conditional (F : Frame J d V) (hw : Law w) (hmu : m ≤ pair w d)
    (i j : I) : lower V m (d i j) ≤ E w (fun k => d j k+d k i) := by
  have hc := cauchy F.hp (fun a => F.z i a+F.z j a) (avg w F.z)
  rw [mixed_avg F hw,square_ends F,square_avg F hw] at hc
  have hz : 0 ≤ 4*V-2*d i j := by
    rw [← square_ends F i j]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (F.hp a) (sq_nonneg _)
  have he := le_sqrt_of_sq_le (hc.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hmu V) hz))
  unfold lower
  linarith only [he]

end Frankl.Triangle
