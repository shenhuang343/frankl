module
public import Frankl.SignalChain

/-!
# Logarithmic derivatives of binary entropy

We use a uniform sign on the entire open interval. The case of a
positive entropy derivative follows the calculation of Costa and
Sadhu, Lemma 4.1.
-/
@[expose] public section
noncomputable section
namespace Frankl.SignalLog
open Real Set SignalChain

def L (x : ℝ) := log (binEntropy x)
def A (x : ℝ) := b₁ x / binEntropy x
def B (x : ℝ) := (b₂ x*binEntropy x-(b₁ x)^2)/(binEntropy x)^2

lemma derivatives {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt L (A x) x ∧ HasDerivAt A (B x) x := by
  have h := (binEntropy_pos hx.1 hx.2).ne'
  have u := entropy_steps.1 x hx
  have v := entropy_steps.2.1 x hx
  refine ⟨u.log h, ?_⟩
  unfold B
  rw [sq (b₁ x)]
  exact v.div u h

lemma cubic {t : ℝ} (ht : 0 ≤ t) : t*(t+1) < exp t+1 := by
  have p := sum_le_exp_of_nonneg ht 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at p
  linarith only [p,mul_nonneg (sq_nonneg (t-2)) (show 0 ≤ t+1 by linarith)]

lemma numerator {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < binEntropy x * (1-b₁ x) + x*(1-x)*(b₁ x)^2 := by
  have a := hx.1
  have b := sub_pos.mpr hx.2
  have h := binEntropy_pos a hx.2
  rcases lt_or_ge (b₁ x) 1 with t|t
  · exact add_pos_of_pos_of_nonneg (mul_pos h (sub_pos.mpr t)) (by positivity)
  have e : exp (b₁ x) + 1 = 1 / x := by
    unfold b₁
    rw [exp_sub,exp_log b,exp_log a]
    field_simp; ring
  have u := cubic (show 0 ≤ b₁ x by linarith)
  rw [e,lt_div_iff₀ a] at u
  have y : binEntropy x = x*b₁ x - log (1-x) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    rw [negMulLog_def]
    unfold b₁
    ring
  have q : -log (1-x)*(1-x) ≤ x := by
    have r := mul_le_mul_of_nonneg_right (one_sub_inv_le_log_of_pos b) b.le
    rw [sub_mul,inv_mul_cancel₀ b.ne'] at r
    linarith
  rw [y]
  apply pos_of_mul_pos_right _ b.le
  linarith only [mul_pos a (sub_pos.mpr u), mul_le_mul_of_nonpos_right q
    (show 1-b₁ x ≤ 0 by linarith), mul_nonneg a.le (sq_nonneg (x*b₁ x))]

lemma log_negative {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : B x < 0 := by
  have h := binEntropy_pos hx.1 hx.2
  have a := hx.1
  have b := sub_pos.mpr hx.2
  have d : b₂ x < 0 := neg_neg_of_pos (by positivity)
  exact div_neg_of_neg_of_pos (sub_neg.mpr ((mul_neg_of_neg_of_pos d h).trans_le (sq_nonneg _)))
    (by positivity)

lemma strengthened {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    B x + A x/(x*(1-x)) < 0 := by
  have h := binEntropy_pos hx.1 hx.2
  have a := hx.1
  have b := sub_pos.mpr hx.2
  unfold A B b₂
  field_simp
  linarith only [numerator hx]

theorem mixed {x p q r : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 ≤ r) (ratio : x*(1-x)*r ≤ p*q) :
    B x*p*q + A x*r < 0 := by
  rcases le_total (A x) 0 with h|h
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (log_negative hx) hp) hq) (mul_nonpos_of_nonpos_of_nonneg h hr)
  have d := mul_pos hx.1 (sub_pos.mpr hx.2)
  have u := mul_le_mul_of_nonneg_left ((le_div_iff₀ d).mpr
    (show r*(x*(1-x)) ≤ p*q by linarith only [ratio])) h
  have k : A x*(p*q/(x*(1-x))) = A x/(x*(1-x))*(p*q) := by ring
  rw [k] at u
  linarith only [u, mul_neg_of_neg_of_pos (strengthened hx) (mul_pos hp hq)]

end Frankl.SignalLog
