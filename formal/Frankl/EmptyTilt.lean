module

public import Frankl.ZeroEvent
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Increasing the sampling mass of the empty row

The distinguished row has score zero. Other rows of score zero keep
their original numerator. The total mass is the normalizing factor mh.
-/

@[expose] public section
noncomputable section
namespace Frankl.EmptyTilt
open Finset Real

def base (x : ℝ) : ℝ := exp (-(178/100*x+327/100*x^2))

lemma base_zero : base 0 = 1 := by simp [base]

lemma base_pos (x : ℝ) : 0 < base x := exp_pos _

lemma linear_upper {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    base x ≤ 1-x/2 := by
  rw [base, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  calc
    (1:ℝ) ≤ (1-x/2)*(x+1) := by nlinarith only [mul_nonneg hx (sub_nonneg.mpr hu)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_trans (by nlinarith only [hx,sq_nonneg x]) (add_one_le_exp _)) (by linarith)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℝ} {o : ι} {L : ℝ}

def num (s : ι → ℝ) (o : ι) (L : ℝ) (a : ι) :=
  if a=o then L else base (s a)

def mass (s : ι → ℝ) (o : ι) (L : ℝ) := ∑ a, num s o L a

def prob (s : ι → ℝ) (o : ι) (L : ℝ) (a : ι) :=
  num s o L a / mass s o L

omit [Fintype ι] in
lemma num_pos (hl : 0 < L) (a : ι) : 0 < num s o L a := by
  unfold num
  split
  · exact hl
  · exact base_pos _

lemma mass_pos (s : ι → ℝ) (o : ι) (hl : 0 < L) : 0 < mass s o L :=
  sum_pos (fun a _ => num_pos hl a) ⟨o,mem_univ _⟩

lemma total (s : ι → ℝ) (o : ι) (hl : 0 < L) : ∑ a, prob s o L a = 1 := by
  simp only [prob,← sum_div]
  exact div_self (mass_pos s o hl).ne'

lemma distinguished : prob s o L o = L / mass s o L := by simp [prob,num]

lemma untouched {a : ι} (h : a ≠ o) : prob s o L a = base (s a) / mass s o L := by
  simp [prob,num,h]

omit [Fintype ι] in
lemma expand (hs : s o = 0) (a : ι) :
    num s o L a = base (s a)+(if a=o then L-1 else 0) := by
  by_cases h : a=o
  · simp [num,h,hs,base_zero]
  · simp [num,h]

lemma change (hs : s o = 0) (L : ℝ) :
    mass s o L = ∑ a, base (s a) + (L-1) := by
  simp only [mass,expand hs,sum_add_distrib, sum_ite_eq',mem_univ,ite_true]

theorem upper (hs : s o = 0) (h : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (ht : 2*(L-1) ≤ ∑ i, s i) : mass s o L ≤ Fintype.card ι := by
  rw [change hs]
  have k := sum_le_sum (s:=univ) fun i _ => linear_upper (h i).1 (h i).2
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,← sum_div] at k
  linarith only [k,ht]

omit [Fintype ι] in
lemma numerator_eq {f : ι → ℝ} (hf : f o = 0) (a : ι) :
    num s o L a * f a = base (s a) * f a := by
  by_cases h : a=o <;> simp [num,h,hf]

lemma moment {f : ι → ℝ} (hf : f o = 0) :
    ∑ a, prob s o L a * f a = (∑ a, base (s a) * f a) / mass s o L := by
  simp only [prob,div_mul_eq_mul_div,numerator_eq hf,← sum_div]

theorem column {f : ι → ℝ} (hf : f o = 0) (hs : s o = 0) (hl : 0 < L)
    (h : ∑ a, base (s a) * f a ≤ ∑ a, base (s a) * s a) :
    ∑ a, prob s o L a * f a ≤ ∑ a, prob s o L a * s a := by
  rw [moment hf,moment hs]
  exact div_le_div_of_nonneg_right h (mass_pos s o hl).le

omit [Fintype ι] in
lemma log_num (hs : s o = 0) (a : ι) :
    log (num s o L a) = -(178/100*s a+327/100*s a^2)+(if a=o then log L else 0) := by
  by_cases h : a=o <;> simp [num,h,hs,base]

lemma entropy_term (hs : s o = 0) (hl : 0 < L) (a : ι) :
    -(prob s o L a * log (prob s o L a)) =
    prob s o L a * log (mass s o L) + 178/100 * (prob s o L a * s a) +
    327/100 * (prob s o L a * s a^2) -
    (if a=o then L * log L / mass s o L else 0) := by
  have h : log (prob s o L a) = log (num s o L a) - log (mass s o L) :=
    log_div (num_pos hl a).ne' (mass_pos s o hl).ne'
  rw [h,log_num hs]
  by_cases z : a=o
  · subst a
    rw [ite_eq_left rfl,ite_eq_left rfl,distinguished]
    ring
  · rw [ite_eq_right z,ite_eq_right z]
    ring

/-- Entropy in nats, including the contribution of the modified numerator. -/
theorem entropy (hs : s o = 0) (hl : 0 < L) :
    (∑ a, -(prob s o L a * log (prob s o L a))) = log (mass s o L) +
    178/100 * (∑ a, prob s o L a * s a) + 327/100 * (∑ a, prob s o L a * s a^2)
    - L * log L / mass s o L := by
  simp only [entropy_term hs hl,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,
    total s o hl,one_mul,sum_ite_eq',mem_univ,ite_true]


lemma empty_input (hl : 0 < L) : mass s o L * prob s o L o = L := by
  rw [distinguished, mul_div_cancel₀ _ (mass_pos s o hl).ne']

lemma empty_square {m h L : ℝ} (hm : 0 < m) (hh : 0 < h) :
    m*(L/(m*h))^2 = L^2/(m*h^2) := by
  field_simp

lemma empty_term {m h L y v : ℝ} (hm : 0 < m) (hh : 0 < h) (hy : 0 < y) :
    (1-exp (-v))*y-v*(L^2/(m*h^2)) ≤
      m*ZeroEvent.loss ((L/(m*h))^2) (y/m) := by
  have z := ZeroEvent.scale (sq_nonneg (L/(m*h))) (div_pos hy hm) hm
  rw [empty_square hm hh,mul_div_cancel₀ _ hm.ne'] at z
  rw [← z]
  simpa only [add_zero] using ZeroEvent.price (v:=v) (div_nonneg (sq_nonneg L)
    (mul_pos hm (sq_pos_of_pos hh)).le) hy (le_refl (0:ℝ))

/-- The ordinary expectation of a row price changes at one row only. -/
theorem adjusted_price (V Z : ι → ℝ) (hs : s o = 0) :
    ∑ i, (V i - num s o L i * Z i) =
    (∑ i, (V i - base (s i) * Z i)) - (L-1)*Z o := by
  have h (i : ι) : V i - num s o L i * Z i =
      (V i-base (s i)*Z i)-(if i=o then (L-1)*Z o else 0) := by
    rw [expand hs]
    by_cases he : i=o <;> simp [he]
    ring
  simp only [h,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]

lemma shift {M m h L z l : ℝ} (hm : 0 < m) (hh : 0 < h) :
    M*((L-1)*z/m-l*(L*log L/(m*h))) =
    M/m*((L-1)*z-l*(L*log L)/h) := by
  field_simp

lemma correction {L z z₀ l u h h₀ : ℝ} (hl : 1 ≤ L)
    (hz : z₀ ≤ z) (ha : 0 ≤ l) (hb : l ≤ u)
    (hp : 0 < h₀) (hh : h₀ ≤ h) :
    (L-1)*z₀-u*(L*log L)/h₀ ≤ (L-1)*z-l*(L*log L)/h := by
  have hw := mul_nonneg (zero_le_one.trans hl) (log_nonneg hl)
  refine sub_le_sub (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hl)) ?_
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb hw) (hp.trans_le hh).le).trans
    (div_le_div_of_nonneg_left (mul_nonneg (ha.trans hb) hw) hp hh)

lemma signed_scale {a b M m w : ℝ} (hw : 0 < w) (hm : w ≤ m) (hM : m ≤ M)
    (h : a ≤ b) :
    (if a < 0 then M/w*a else a) ≤ M/m*b := by
  have hp := hw.trans_le hm
  have hq := hp.trans_le hM
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (div_pos hq hp).le)
  split
  next ha => exact mul_le_mul_of_nonpos_right (div_le_div_of_nonneg_left hq.le hw hm) ha.le
  next ha =>
    exact le_mul_of_one_le_left (le_of_not_gt ha) ((one_le_div hp).mpr hM)

lemma self_denominator {L m h a : ℝ}
    (hl : 0 < L) (hm : 0 < m) (hh : 0 < h) (ha : 0 < a) :
    m * (2 * (2*(L/(m*h))*a) * a^2 / (2*(L/(m*h))*a + a^2)) =
      2*a/(1/(m*a)+h/(2*L)) := by
  field_simp

end Frankl.EmptyTilt
