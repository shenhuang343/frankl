module
public import Frankl.CouplingGain

/-!
# A finite obstruction to uniform product mixtures

The assumptions are separated into the same-label estimate R, a bound
on the total variation v, a centered second moment for e and the
independent-label output estimate. All rates use bits.
-/
@[expose] public section
noncomputable section
namespace Frankl.CouplingRate
open Real

theorem error_budget {L T D v e : ℝ}
    (hl : 0 < L) (ht : 0 ≤ T) (hd : 0 ≤ D) (hd' : D ≤ L/2048)
    (ht' : T ≤ L+D) (tv : v^2 ≤ log 2 * D*T)
    (cost : e^2 ≤ 8*log 2 * D * ((9+81*(17/250))*T+9*v)) :
    e ≤ (91/10)*√(D*L) := by
  have logb : log 2 ≤ 0.694 := by linarith [log_two_lt_d9]
  have tvb : v^2 ≤ (0.694:ℝ)*(L/2048)*(L+L/2048) := by
    apply tv.trans
    have u : T ≤ L+L/2048 := by linarith
    gcongr
  have h : v ≤ L/50 := by nlinarith [sq_nonneg (v-L/50)]
  have p : (9+81*(17/250))*T+9*v ≤ 14.8*L := by linarith
  have k : 0 ≤ log 2 := by linarith [log_two_gt_d9]
  have b : e^2 ≤ 8*0.694*D*(14.8*L) := by
    apply cost.trans
    calc
      _ ≤ 8*log 2*D*(14.8*L) := by gcongr
      _ ≤ _ := by gcongr
  have z := sq_sqrt (mul_nonneg hd hl.le)
  have j : e^2 ≤ ((91/10)*√(D*L))^2 := by
    rw [mul_pow,z]
    linarith only [b,mul_nonneg hd hl.le]
  exact le_of_sq_le_sq j (by positivity)

/-- Reading all closed model factors first, identically, lets D0 charge
just the divergences on nonclosed factors. The two histories contribute
twice D0 to the error and D0 once to the model size. -/
theorem same_label {L H D D₀ R : ℝ} (hd : D₀ ≤ D)
    (joint : (H+D₀)*log 2 + 0.71*R - 15*(2*log 2*D₀) ≤ L*log 2) :
    0.71*R ≤ log 2*((L-H)+29*D) := by
  linarith only [joint,mul_le_mul_of_nonneg_left hd (show 0 ≤ log 2 by
    linarith [log_two_gt_d9])]

theorem charge_budget {L T A D R η e : ℝ}
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hl : 0 ≤ η) (hu : η ≤ 1/8)
    (size : T = L-A+D)
    (part : 0.71*R ≤ log 2*(A+29*D))
    (union : (1+2*η)*T ≤ L+(16/5)*R+e+8*D) :
    2*η*L ≤ 98*(A+D)+e := by
  subst T
  have u : log 2*(A+29*D) ≤ 0.694*(A+29*D) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [log_two_lt_d9]
  linarith only [u,part,union,ha,hd,mul_le_mul_of_nonneg_right hu ha,mul_nonneg hl hd]

theorem eliminate {L A D η e : ℝ} (hL : 0 < L) (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hp : 0 < η) (hu : η ≤ 1/8) (small : A+D ≤ η^2*L/32)
    (err : e ≤ (91/10)*√(D*L))
    (price : 2*η*L ≤ 98*(A+D)+e) : False := by
  have a : √(D*L) ≤ (177/1000)*η*L := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right
      (show D ≤ η^2*L/32 by linarith) hL.le,sq_nonneg (η*L)]
  have h : η^2*L ≤ η*L/8 := by
    linarith only [mul_le_mul_of_nonneg_right hu (mul_pos hp hL).le]
  linarith only [a, price, err, small, h, mul_pos hp hL]

theorem obstruction {L T A D R η v e : ℝ}
    (hL : 0 < L) (ht : 0 ≤ T) (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hp : 0 < η) (hu : η ≤ 1/8)
    (size : T = L-A+D)
    (part : 0.71*R ≤ log 2*(A+29*D))
    (tv : v^2 ≤ log 2 * D*T)
    (cost : e^2 ≤ 8*log 2 * D * ((9+81*(17/250))*T+9*v))
    (union : (1+2*η)*T ≤ L+(16/5)*R+e+8*D) :
    η^2*L/32 < A+D := by
  by_contra! bad
  have h : η^2 ≤ 1/64 := by nlinarith
  have h' : D ≤ L/2048 := by
    linarith only [ha, bad, mul_le_mul_of_nonneg_right h hL.le]
  exact eliminate hL ha hd hp hu bad
    (error_budget hL ht hd h' (by linarith) tv cost)
    (charge_budget ha hd hp.le hu size part union)

end Frankl.CouplingRate
