module

public import Frankl.RateError

/-!
# The denominator of the sufficient average is stable
-/

@[expose] public section
namespace Frankl.TwoRounds
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {p : DegreePlan} {F : ℝ}

lemma pay_regular (v : p.Range) :
    p.D ≤ p.regularPay := by
  have g := mul_nonneg (sub_nonneg.mpr v.small.le) (sub_nonneg.mpr v.step)
  rw [DegreePlan.regularPay,v.formula]
  linarith only [g]

lemma regular_lower (v : p.Range) :
    2*(p.r+1)*p.D ≤ p.regularRate := by
  have a : 0 ≤ p.r := by linarith only [v.order]
  have u : 0 ≤ p.r+1 := by linarith only [a]
  have d : 0 ≤ p.a := by linarith only [v.degree]
  have y : p.h*(p.h+1) ≤ p.h*(p.r+1) :=
    mul_le_mul_of_nonneg_left (by linarith only [v.small]) v.positive.le
  have q : p.a^2 ≤ p.x^2 := pow_le_pow_left₀ d v.step 2
  have j : p.D+p.h ≤ p.r*p.x^2 := by
    have e : p.a+2 ≤ p.x^2 := by nlinarith only [q,v.degree]
    linarith only [v.formula,v.small,mul_le_mul_of_nonneg_left e a]
  rw [DegreePlan.regularRate]
  linarith only [y,mul_le_mul_of_nonneg_left j u,mul_le_mul_of_nonneg_left (pay_regular v) u]

lemma rate_change (q : Scale p F) :
    |profit p F-p.regularRate| ≤ 8*(p.r+1) := by
  have e : profit p F-p.regularRate =
      ((p.r+1)*(p.a+1)-p.h)*fee p F + (p.r+1)*(gain p F 1-gain p F 0) +
      fracVar (p.level 0)/F^2 := by
    unfold profit base price unitPay slope DegreePlan.mid DegreePlan.regularRate DegreePlan.regularPay
    ring
  have v := q.range
  have b : 0 ≤ p.r+1 := by linarith only [v.order]
  have j : 0 ≤ (p.r+1)*(p.a+1)-p.h := by
    linarith only [v.small, mul_nonneg b (show 0 ≤ p.a by linarith only [v.degree])]
  have c : |((p.r+1)*(p.a+1)-p.h)*fee p F| ≤ 5*(p.r+1) := by
    rw [abs_mul,abs_of_nonneg j]
    have t := q.fee_with (show 0 ≤ p.a+1 by linarith only [v.degree]) le_rfl
    rw [abs_mul,abs_of_nonneg (show 0 ≤ p.a+1 by linarith only [v.degree])] at t
    linarith only [mul_le_mul_of_nonneg_left t b,mul_nonneg v.positive.le (abs_nonneg (fee p F))]
  have l := abs_le.mp (q.gain_bound (Or.inl rfl))
  have m := abs_le.mp (q.gain_bound (Or.inr rfl))
  have z := div_nonneg (fracVar_range (p.level 0)).1 (sq_nonneg F)
  have u : fracVar (p.level 0)/F^2 ≤ 1 := by
    rw [div_le_one (pow_pos q.pos 2)]
    nlinarith only [q.min,(fracVar_range (p.level 0)).2]
  rw [e,abs_le]
  constructor <;> linarith only [v.order,(abs_le.mp c).1,(abs_le.mp c).2,u,z,
    mul_le_mul_of_nonneg_left l.1 b,mul_le_mul_of_nonneg_left l.2 b,
    mul_le_mul_of_nonneg_left m.1 b,mul_le_mul_of_nonneg_left m.2 b]

lemma rate_bounds (q : Scale p F) :
    (p.r+1)*p.D ≤ profit p F ∧ p.regularRate ≤ 2*profit p F := by
  have a := (abs_le.mp (rate_change q)).1
  have v := q.range
  have b := mul_le_mul_of_nonneg_left v.large (show 0 ≤ p.r+1 by linarith only [v.order])
  constructor <;> linarith only [a,b,regular_lower v,v.order]



lemma control {k D F R P V B : ℝ}
    (h : 0 < k) (d : 0 < D) (f : D ≤ F) (u : 0 ≤ V)
    (r : 0 ≤ R) (v : k*D ≤ P) (x : R ≤ 2*P)
    (a : |P-R| ≤ 8*k) (b : |B-k*F*V| ≤ 4*k*V) :
    |B/(F^2*P)*R/k - V/F| ≤ 16*V/D^2 := by
  have y := d.trans_le f
  have t := (mul_pos h d).trans_le v
  have m : |(B-k*F*V)*R| * D^2 ≤ 8*V*k*(F^2*P) := by
    rw [abs_mul,abs_of_nonneg r]
    have j := mul_le_mul b x r (by positivity)
    have n := mul_le_mul j (pow_le_pow_left₀ d.le f 2) (sq_nonneg _) (by positivity)
    linarith only [n]
  have z : |k*F*V*(R-P)| * D^2 ≤ 8*V*k*(F^2*P) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ k*F*V),abs_sub_comm R P]
    have j := mul_le_mul_of_nonneg_left a (show 0 ≤ k*F*V by positivity)
    have n := mul_le_mul_of_nonneg_right j (sq_nonneg D)
    have l := mul_le_mul f v (by positivity) y.le
    linarith only [n,mul_le_mul_of_nonneg_left l (show 0 ≤ 8*V*k*F by positivity)]
  rw [show B/(F^2*P)*R/k - V/F =
    ((B-k*F*V)*R+k*F*V*(R-P))/(k*(F^2*P)) by field_simp;ring,
    abs_div,abs_of_pos (by positivity : 0 < k*(F^2*P)),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have g := mul_le_mul_of_nonneg_right (abs_add_le ((B-k*F*V)*R) (k*F*V*(R-P))) (sq_nonneg D)
  linarith only [g,m,z]

theorem uniform_error {r a h : ℕ} (z : 4 ≤ r) (e : 2^r-1=r*a+h) (s : h < r) :
    let p := certPlan r a h
    let t := root r a h
    let V := spread p (highShare r a h t)
    |(meanBound r a h t-target r a h (factor r))*p.regularRate/(r+1:ℝ)
      - V/factor r| ≤ 16*V/(den r)^2 := by
  have w := factor_le z e s
  have q := full_scale z e s le_rfl w
  have v := q.range
  have d := den_pos (show 0 < r by omega)
  have b := show 0 ≤ (certPlan r a h).regularRate from
    le_trans (show (0:ℝ) ≤ 2*(r+1:ℝ)*den r by positivity) (regular_lower v)
  dsimp only
  rw [corrected_formula z e s le_rfl w,sub_sub_cancel]
  exact control (by positivity) d q.bound (spread_pos z e s).le b
    (rate_bounds q).1 (rate_bounds q).2 (rate_change q) (spread_estimate z e s)


end Frankl.TwoRounds
