module
public import Frankl.CommonSlope

/-!
# A single column with arbitrary dependence on its own prefix

All losses are zero at a marked deterministic omission. A mark has
the same mass given every public threshold history.
-/
@[expose] public section
noncomputable section
namespace Frankl.CommonMean
open Real Set SignalMean CommonBinary CommonSlope

variable {I S : Type} [Fintype I] [Fintype S]

def entropy (w x : I → ℝ) := E w (fun i => h (x i))
def score (w x : I → ℝ) := E w (fun i => CommonBinary.profile (x i))
def charge (w x a : I → ℝ) := E w (fun i => loss (x i) (a i))
def localGain (w x a : I → ℝ) := 2*E w a*entropy w x+(score w x)^2
def minH (x : I → ℝ) (i j : I) := h (min (x i) (x j))

variable {w x a : I → ℝ} {y : ℝ}

lemma gain_basic (hw : Law w) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) :
    2*E w a*entropy w x+(entropy w x)^2 ≤ localGain w x a := by
  have u : 0 ≤ entropy w x := SignalMean.nonneg hw fun i => nn (hx i)
  have b : entropy w x ≤ score w x := mono hw (fun i => (profile_range (hx i)).1)
  exact add_le_add_right (pow_le_pow_left₀ u b 2) _

lemma local_bound (hw : Law w) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1)
    (ha : ∀ i, a i=0 ∨ (a i=1 ∧ x i=1)) : localGain w x a ≤ pair w (minH x) := by
  have b := pair_mono hw fun i j => CommonBinary.marked (hx i) (hx j) (ha i) (ha j)
  rw [SignalMean.pair_add,SignalMean.pair_mul,SignalMean.pair_add,SignalMean.pair_mul,SignalMean.pair_mul] at b
  unfold localGain entropy score minH
  linarith only [b]

lemma common {v : S → ℝ} {u : S → I → ℝ}
    (hv : Law v) (hu : ∀ s, Law (u s)) (m : ∀ i, E v (fun s => u s i) = w i)
    (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) (ha : ∀ i, a i=0 ∨ (a i=1 ∧ x i=1))
    (mark : ∀ s, E (u s) a = E w a) :
    localGain w x a ≤ E v (fun s => pair (u s) (minH x)) := by
  apply le_trans _ (mono hv fun s => local_bound (hu s) hx ha)
  unfold localGain entropy score
  simp only [mark]
  rw [SignalMean.add,SignalMean.mul,square hv,marg m,marg m]
  exact le_add_of_nonneg_right (SignalMean.nonneg hv (fun _ => sq_nonneg _)) |>.trans_eq
    (by ring)

lemma loss_range (hw : Law w) (x a : I → ℝ) :
    0 ≤ charge w x a ∧ charge w x a ≤ 1-entropy w x := by
  constructor
  · apply SignalMean.nonneg hw
    intro i
    unfold loss
    split
    · exact le_rfl
    · exact sub_nonneg.mpr (unit _)
  · have u : ∀ i, loss (x i) (a i) ≤ 1-h (x i) := by
      intro i
      have b := sub_nonneg.mpr (unit (x i))
      unfold loss
      split
      · exact b
      rcases le_total (x i) (1/2) with t|t
      · rw [max_eq_left t,half,sub_self]; exact b
      rw [max_eq_right t]
    have b := mono hw u
    rw [SignalMean.sub,SignalMean.const hw] at b
    exact b

lemma average (hy : y ∈ Ioc (1/2:ℝ) (5/8)) (hw : Law w)
    (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) (ha : ∀ i, a i=0 ∨ (a i=1 ∧ x i=1)) :
    2*(E w x-E w a)-2*score w x/√(h y)+entropy w x/h y ≤
      2*y-1+slope y*(charge w x a-(1-h y)) := by
  have b := mono hw fun i => CommonSlope.charge hy (hx i) (ha i)
  simp only [div_eq_mul_inv, SignalMean.add,SignalMean.sub,SignalMean.right,SignalMean.mul,
    SignalMean.const hw] at b
  simpa only [score,entropy,charge,div_eq_mul_inv] using b

lemma rescale {e u : ℝ} (hy : y ∈ Ioc (1/2:ℝ) (5/8)) (he : 0 ≤ e)
    (hu : 0 ≤ u) (cost : u ≤ 1-e) :
    slope y * e * (u-(1-h y)) ≤ price y * (u-rate y*e) := by
  have z : 0 < slope y := div_pos (mul_pos (by norm_num) ln) (log_bounds hy).1
  have g := hpos hy
  have k : price y*(u-rate y*e) = slope y*((h y)^2*u-h y*(1-h y)*e) := by
    unfold price rate; field_simp
  rw [k,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ z.le
  rcases le_total e ((h y)^2) with t|t
  · linarith only [mul_nonneg hu (sub_nonneg.mpr t),mul_nonneg he (sq_nonneg (1-h y))]
  · linarith only [mul_nonneg (sub_nonneg.mpr cost) (sub_nonneg.mpr t),sq_nonneg (e-h y)]

lemma residual {q e s r u : ℝ} (hy : y ∈ Ioc (1/2:ℝ) (5/8)) (he : 0 ≤ e)
    (hu : 0 ≤ u) (cost : u ≤ 1-e)
    (pay : 2*(q-r)-2*s/√(h y)+e/h y ≤ 2*y-1+slope y*(u-(1-h y))) :
    (2*q-(2*y-1)+price y*rate y)*e ≤ 2*r*e+s^2+price y*u := by
  have b := mul_le_mul_of_nonneg_right pay he
  have t := hpos hy
  have k : (2*s/√(h y)-e/h y)*e ≤ s^2 := by
    have z : (2*s/√(h y)-e/h y)*e = s^2-(s-e/√(h y))^2 := by
      rw [sub_sq,div_pow,sq_sqrt t.le]
      ring
    rw [z]
    exact sub_le_self _ (sq_nonneg _)
  linarith only [b,k,rescale hy he hu cost]

theorem obstruction (hy : y ∈ Ioc (1/2:ℝ) (5/8)) (hw : Law w)
    (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) (ha : ∀ i, a i=0 ∨ (a i=1 ∧ x i=1))
    {q : ℝ} (cap : q ≤ E w x) :
    (2*q-(2*y-1)+price y*rate y)*entropy w x ≤ localGain w x a+price y*charge w x a := by
  have e : 0 ≤ entropy w x := SignalMean.nonneg hw fun i => nn (hx i)
  have b := loss_range hw x a
  have u := residual hy e b.1 b.2 (average hy hw hx ha)
  unfold localGain
  linarith only [u,mul_le_mul_of_nonneg_right cap e]

end Frankl.CommonMean
