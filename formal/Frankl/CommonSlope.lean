module
public import Frankl.CommonBinary

/-!
# Tangent with the exact binary entropy rate

y is the reference probability of omission, between one half and
five eighths. The theorem includes null and deterministic cells.
-/
@[expose] public section
noncomputable section
namespace Frankl.CommonSlope
open Real Set CommonBinary

def ell (y : ℝ) := log y-log (1-y)
def slope (y : ℝ) := 2*log 2 / ell y
def rate (y : ℝ) := (1-h y)/h y
def price (y : ℝ) := slope y * (h y)^2
def loss (x a : ℝ) := if a = 1 then 0 else 1-h (max (1/2) x)

variable {y x a : ℝ}

lemma domain (hy : y ∈ Ioc (1/2:ℝ) (5/8)) : y ∈ Ioo (0:ℝ) 1 :=
  ⟨by linarith [hy.1],by linarith [hy.2]⟩

lemma log_bounds (hy : y ∈ Ioc (1/2:ℝ) (5/8)) :
    0 < ell y ∧ ell y ≤ 0.516 := by
  have d := domain hy
  have a := sub_pos.mpr d.2
  unfold ell
  constructor
  · exact sub_pos.mpr (log_lt_log a (by linarith [hy.1]))
  rw [← log_div d.1.ne' a.ne',log_le_iff_le_exp (div_pos d.1 a)]
  have b := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 0.516 by norm_num) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at b
  exact le_trans ((div_le_iff₀ a).mpr
    (show y ≤ 5/3*(1-y) by linarith [hy.2])) (by linarith only [b])

lemma h_bound (hy : y ∈ Ioc (1/2:ℝ) (5/8)) : 3/4 ≤ h y := by
  have d := domain hy
  linarith only [hy.2,high ⟨hy.1.le,d.2.le⟩]

lemma hpos (hy : y ∈ Ioc (1/2:ℝ) (5/8)) : 0 < h y := by
  linarith only [h_bound hy]

lemma price_bounds (hy : y ∈ Ioc (1/2:ℝ) (5/8)) :
    1 < price y ∧ 1 + price y*rate y < price y := by
  have a := log_bounds hy
  have b : 8/3 < slope y := by
    unfold slope
    apply (lt_div_iff₀ a.1).mpr
    linarith only [log_two_gt_d9,a.2]
  have g := h_bound hy
  have u := hpos hy
  have l : slope y*h y*(2*h y-1) > 1 := by
    have t := mul_lt_mul_of_pos_right b u
    have r : 2 < slope y*h y := by linarith only [g,t]
    linarith only [mul_lt_mul_of_pos_right r (show 0 < 2*h y-1 by linarith),g]
  have eq : price y-price y*rate y=slope y*h y*(2*h y-1) := by
    unfold price rate
    field_simp; ring
  have r : 0 ≤ rate y := div_nonneg (sub_nonneg.mpr (unit y)) u.le
  have p : 0 ≤ price y := mul_nonneg (by linarith only [b]) (sq_nonneg _)
  constructor <;> linarith only [l,eq,mul_nonneg p r]

lemma root_secant (hx : 1/2 ≤ x) (hxy : x ≤ y) (h1 : y ≤ 1) :
    (1-y)*√(h x) ≤ (1-x)*√(h y) := by
  have a : 0 ≤ x := by linarith
  have u := nn ⟨a,hxy.trans h1⟩
  have v := nn ⟨a.trans hxy,h1⟩
  have j := secant a hxy h1
  apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr (hxy.trans h1)) (sqrt_nonneg _))
  rw [mul_pow,mul_pow,sq_sqrt u,sq_sqrt v]
  have l : 0 ≤ 1-y := sub_nonneg.mpr h1
  have t := sub_le_sub_left hxy 1
  linarith only [mul_le_mul t j (mul_nonneg l u) (l.trans t)]

lemma root_error (hy : y ∈ Ioc (1/2:ℝ) (5/8)) (hx : x ∈ Icc (1/2:ℝ) 1) :
    (1-√(h x)/√(h y))^2*(1-y)^2 ≤ (x-y)^2 := by
  have a := domain hy
  have t := sqrt_pos_of_pos (hpos hy)
  rw [← mul_pow]
  rcases le_total x y with h|h
  · have d := sqrt_le_sqrt (decreasing hx.1 h a.2.le)
    have e := root_secant hx.1 h a.2.le
    rw [← neg_sq (x-y),← neg_sq ((1-√(CommonBinary.h x)/√(CommonBinary.h y))*(1-y))]
    apply pow_le_pow_left₀ _ _ 2
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ((le_div_iff₀ t).mpr (by simpa using d))) (sub_nonneg.mpr a.2.le))
    · field_simp; linarith only [e]
  · have d := sqrt_le_sqrt (decreasing hy.1.le h hx.2)
    have e := root_secant hy.1.le h hx.2
    apply pow_le_pow_left₀ _ _ 2
    · exact mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ t).mpr (by simpa using d)))
        (sub_nonneg.mpr a.2.le)
    · field_simp; linarith only [e]

theorem majorant (hy : y ∈ Ioc (1/2:ℝ) (5/8)) (hx : x ∈ Icc (1/2:ℝ) 1) :
    2*x-1+(1-√(h x)/√(h y))^2 ≤ 2*y-1+slope y*(h y-h x) := by
  have a := tangent ⟨show 0 ≤ x by linarith [hx.1],hx.2⟩ (domain hy)
  have b : ell y ≤ 4*(1-y)^2 := by nlinarith only [hy.2,(log_bounds hy).2]
  have u := mul_le_mul_of_nonneg_left b (sq_nonneg (1-√(h x)/√(h y)))
  have t := (log_bounds hy).1
  have e : slope y * ell y = 2*log 2 := div_mul_cancel₀ _ t.ne'
  change 2*(x-y)^2 ≤ (h y-h x)*log 2 - ell y*(x-y) at a
  apply le_of_mul_le_mul_right _ t
  linarith only [a,u,root_error hy hx,congrArg (fun z => z*(h y-h x)) e]

lemma low (hy : y ∈ Ioc (1/2:ℝ) (5/8)) (hx : x ∈ Icc (0:ℝ) (1/2)) :
    2*x-2*profile x/√(h y)+h x/h y ≤ 2*y-1+slope y*(h y-1) := by
  have a := majorant hy (x := 1/2) ⟨le_rfl,by norm_num⟩
  rw [half,sqrt_one] at a
  have u := sqrt_pos_of_pos (hpos hy)
  have z : h x/h y = h x/(√(h y))^2 := by rw [sq_sqrt (hpos hy).le]
  have b : profile x=h x := by simp only [profile,hx.2,ite_true]
  rw [b,z]
  have w : 2*x-2*h x/√(h y)+h x/√(h y)^2 =
      2*x-h x+h x*(1-1/√(h y))^2 := by field_simp; ring
  rw [w]
  linarith only [a,lower hx,mul_le_mul_of_nonneg_right (unit x) (sq_nonneg (1-1/√(h y)))]

theorem charge (hy : y ∈ Ioc (1/2:ℝ) (5/8)) (hx : x ∈ Icc (0:ℝ) 1)
    (ha : a=0 ∨ (a=1 ∧ x=1)) :
    2*(x-a)-2*profile x/√(h y)+h x/h y ≤
      2*y-1+slope y*(loss x a-(1-h y)) := by
  rcases ha with rfl|⟨rfl,rfl⟩
  · rcases le_or_gt x (1/2) with i|i
    · have g : loss x 0 = 0 := by rw [loss,ite_eq_right zero_ne_one,max_eq_left i,half,sub_self]
      rw [g]
      linarith only [low hy ⟨hx.1,i⟩]
    · have g : loss x 0 = 1-h x := by rw [loss,ite_eq_right zero_ne_one,max_eq_right i.le]
      have j : profile x = √(h x) := by rw [profile,ite_eq_right i.not_ge]
      have z : (√(h x)/√(h y))^2 = h x/h y := by
        rw [div_pow,sq_sqrt (nn hx),sq_sqrt (hpos hy).le]
      have t := majorant hy ⟨i.le,hx.2⟩
      rw [sub_sq,z] at t
      rw [g,j,mul_div_assoc]
      linarith only [t]
  · have a := low hy (x := 0) (by norm_num)
    have u : profile 1 = 0 := by norm_num [profile]
    have v : profile 0 = 0 := by norm_num [profile]
    simp only [h0,v] at a
    rw [h1,u,show loss 1 1=0 by simp [loss]]
    linarith only [a]

end Frankl.CommonSlope
