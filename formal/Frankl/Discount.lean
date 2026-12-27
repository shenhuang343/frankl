module

public import Frankl.MarkScore

/-!
# Suppression of nearly full rows

After the cubic majorant has been applied, a quadratic penalty
on large unions makes it possible to subtract almost the whole
marked mass. The statements allow fractional marks.
-/

@[expose] public section
noncomputable section
namespace Frankl.Discount
open Real Finset

def R (a b c t : ℝ) := 1+a*t+b*t^2+c*t^3
def retained (g k r t : ℝ) := g-k*(max 0 (t-r))^2

lemma cubic {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hl : -1 ≤ t) (hu : t ≤ 1) :
    R a b c t ≤ R a b c 1 ∧
    R a b c 1-R a b c t ≤ 3*R a b c 1*(1-t) := by
  have ht : 0 ≤ 1-t := by linarith
  have ht' : 0 ≤ 1+t := by linarith
  have h₁ : 0 ≤ 1-t^2 := by linarith only [mul_nonneg ht ht']
  have h₂ : 0 ≤ 1+t+t^2 := by linarith only [ht',sq_nonneg t]
  have h₃ : 0 ≤ 1-t^3 := by linarith only [mul_nonneg ht h₂]
  have h₄ : 0 ≤ 2-t-t^2 := by linarith only [h₁,ht]
  unfold R
  constructor
  · linarith only [mul_nonneg ha ht,mul_nonneg hb h₁,mul_nonneg hc h₃]
  · linarith only [ht,mul_nonneg ha ht,mul_nonneg hb ht,
      mul_nonneg hb (sq_nonneg (1-t)),mul_nonneg hc (mul_nonneg ht h₄)]

lemma damping {t r k : ℝ} (ht : t ≤ 1) (hr : 0 ≤ r) (hu : r ≤ 1) (hk : 0 ≤ k) :
    exp (-k*(max 0 (t-r))^2) ≤ exp (-k*(1-r)^2)+2*k*(1-t) := by
  let x := max 0 (t-r)
  let h := k*((1-r)^2-x^2)
  have hx : 0 ≤ x := le_max_left _ _
  have he : t-r ≤ x := le_max_right _ _
  have hl : x ≤ 1-r := max_le (by linarith) (by linarith)
  have hb : 0 ≤ (1-r)^2-x^2 := sub_nonneg.mpr (by gcongr)
  have hh : 0 ≤ h := mul_nonneg hk hb
  have hf : h ≤ 2*k*(1-t) := by
    have hx' := mul_le_mul (show 1-r-x ≤ 1-t by linarith)
      (show 1-r+x ≤ 2 by linarith) (by linarith) (by linarith)
    unfold h
    linarith only [mul_le_mul_of_nonneg_left hx' hk]
  have hz : exp (-k*x^2) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (sq_nonneg _))
  have ha := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-h)) (exp_pos (-k*x^2)).le
  rw [← exp_add,show -k*x^2 + -h = -k*(1-r)^2 by unfold h; ring] at ha
  change exp (-k*x^2) ≤ _
  linarith only [ha,mul_le_mul_of_nonneg_right hz hh,hf]

theorem row {a b c t r k g z θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hl : -1 ≤ t) (ht : t ≤ 1) (hr : 0 ≤ r) (hu : r ≤ 1) (hk : 0 ≤ k)
    (hθ : 0 ≤ θ) (hm : θ ≤ 1)
    (h : exp g ≤ R a b c t) (hz : R a b c 1*exp (-k*(1-r)^2) ≤ z) :
    exp (retained g k r t) ≤ R a b c t +
      θ*(z-R a b c 1+(3+2*k)*R a b c 1*(1-t)) := by
  have hs := cubic ha hb hc hl ht
  have hv : exp (retained g k r t) ≤ R a b c t := by
    apply le_trans _ h
    apply exp_le_exp.mpr
    exact sub_le_self _ (mul_nonneg hk (sq_nonneg _))
  have hw : exp (retained g k r t) ≤ z+2*k*R a b c 1*(1-t) := by
    unfold retained
    rw [sub_eq_add_neg,← neg_mul,exp_add]
    have h₁ := mul_le_mul (h.trans hs.1) (damping ht hr hu hk)
      (exp_pos _).le ((exp_pos _).le.trans (h.trans hs.1))
    linarith only [h₁,hz]
  linarith only [mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hm),
    mul_le_mul_of_nonneg_left hw hθ,mul_le_mul_of_nonneg_left hs.2 hθ]

theorem integrate {Ω : Type*} [Fintype Ω] (ν t r f : Ω → ℝ)
    {a b c z k q m e σ : ℝ} (hv : ∀ i, 0 ≤ ν i)
    (total : ∑ i, ν i = q) (avg : ∑ i, ν i*t i = q-1)
    (sq : ∑ i, ν i*t i^2 = q-1) (cube : ∑ i, ν i*t i^3 = q-1-σ)
    (marks : ∑ i, ν i*r i = m)
    (budget : ∑ i, ν i*r i*(1-t i) = e)
    (inequality : ∀ i, exp (f i) ≤ R a b c (t i) +
        r i*(z-R a b c 1+(3+2*k)*R a b c 1*(1-t i))) :
    ∑ i, ν i*exp (f i) ≤
      1+(q-m-1)*R a b c 1 + m*z + (3+2*k)*R a b c 1*e - c*σ := by
  have h (i : Ω) : ν i*exp (f i) ≤
      ν i+a*(ν i*t i)+b*(ν i*t i^2)+c*(ν i*t i^3)+
        (z-R a b c 1)*(ν i*r i)+(3+2*k)*R a b c 1*(ν i*r i*(1-t i)) := by
    have ht := mul_le_mul_of_nonneg_left (inequality i) (hv i)
    unfold R at *
    linarith only [ht]
  have hs := sum_le_sum (s := univ) fun i _ => h i
  simp only [sum_add_distrib,← mul_sum,total,avg,sq,cube,marks,budget] at hs
  unfold R at hs ⊢
  linarith only [hs]

theorem absorb {d g H L q k c s r : ℝ} (hs : 0 ≤ s) (hh : 0 < H)
    (hr : 0 < r) (hc : k*H ≤ c) (hb : r ≤ H-c*s)
    (hg : g+q-k*s-log r ≤ d) (he : H ≤ L) :
    g+q-log L ≤ d := by
  have h := Real.log_le_sub_one_of_pos (div_pos hr hh)
  rw [log_div hr.ne' hh.ne'] at h
  have hu : r/H ≤ 1-k*s := by
    rw [div_le_iff₀ hh]
    linarith only [hb,mul_le_mul_of_nonneg_right hc hs]
  linarith only [h,hg,hu,Real.log_le_log hh he]

end Frankl.Discount
