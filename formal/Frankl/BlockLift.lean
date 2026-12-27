module
public import Frankl.BlockRate
public import Mathlib.Analysis.Real.Sqrt

/-!
# Removing directions detected by conditional forecasts

The matrix argument supplies the singular vectors. The estimates here
work with their norms and matrix entries after the bases have been chosen.
-/

@[expose] public section
noncomputable section
namespace Frankl.BlockLift
open Finset Real

variable {I : Type*} [Fintype I]

theorem prediction (p keep x f : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hi : ∀ i, keep i ≤ 1)
    (binary : ∀ i, x i = 0 ∨ x i = 1)
    (fl : ∀ i, 0 ≤ f i) (fh : ∀ i, f i ≤ 1) :
    ∑ i, p i * (x i - f i)^2 ≤
      (∑ i, p i * keep i * (x i - f i)^2) + ∑ i, p i * (1-keep i) := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hl : -1 ≤ x i - f i := by rcases binary i with h|h <;> linarith [fh i]
  have hu : x i - f i ≤ 1 := by rcases binary i with h|h <;> linarith [fl i]
  have h : (x i - f i)^2 ≤ 1 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h
    (mul_nonneg (hp i) (sub_nonneg.mpr (hi i)))]

theorem error_bit {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) :
    min p (1-p) ≤ 2 * p * (1-p) := by
  rcases le_total p (1-p) with h|h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    nlinarith

theorem small_values (v : I → ℝ) {b t : ℝ}
    (v0 : ∀ i, 0 < v i) (v1 : ∀ i, v i ≤ 1)
    (b0 : 0 < b)
    (det : b^(Fintype.card I) ≤ ∏ i, v i) (bad : Finset I)
    (small : ∀ i ∈ bad, v i ≤ t) :
    (bad.card:ℝ)*(-log t) ≤ (Fintype.card I:ℝ)*(-log b) := by
  have h := log_le_log (pow_pos b0 _) det
  rw [log_pow,log_prod (fun i _ => (v0 i).ne')] at h
  have u : ∑ i, log (v i) ≤ ∑ i ∈ bad, log (v i) := by
    apply sum_le_sum_of_subset_of_nonpos (subset_univ _)
    intro i _ _
    exact log_nonpos (v0 i).le (v1 i)
  have w := sum_le_sum (s := bad) (fun i hi => log_le_log (v0 i) (small i hi))
  rw [sum_const,nsmul_eq_mul] at w
  linarith

theorem lift_loss {a b r n t v : ℝ} (v0 : 0 < t) (vt : t ≤ v)
    (ha : a ≤ n) (hb : -b ≤ n) (hn : 0 ≤ n)
    (eq : v^2*r = 2*v*a-b) :
    r ≤ (2/t + 1/t^2)*n := by
  have hv := v0.trans_le vt
  have h : r ≤ (2/v + 1/v^2)*n := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hv)
    rw [eq]
    have ht : v^2*((2/v + 1/v^2)*n) = 2*v*n+n := by field_simp
    rw [ht]
    linarith only [mul_le_mul_of_nonneg_left ha hv.le,hb]
  apply h.trans
  gcongr

theorem aggregate (x n : I → ℝ) {c V : ℝ}
    (hc : 0 ≤ c) (bound : ∀ i, x i ≤ c * n i)
    (budget : ∑ i, n i ^ 2 ≤ V) :
    ∑ i, x i ≤ c * √((Fintype.card I:ℝ)*V) := by
  have h := sum_le_sum (s := univ) (fun i _ => bound i)
  rw [← mul_sum] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hc
  have e := sum_mul_sq_le_sq_mul_sq (univ : Finset I) (fun _ => (1:ℝ)) n
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at e
  exact (le_sqrt_of_sq_le (e.trans (mul_le_mul_of_nonneg_left budget (by positivity))))

theorem square_budget {e U H L v k r : ℝ} (hL : 0 < L)
    (hu : 0 ≤ U) (he : 0 ≤ e) (hl : L ≤ e+U)
    (cap : U^2 ≤ (r-k)*(L*v*k + H))
    (vk : 0 ≤ v) :
    L^2 ≤ 2*L*e + L*v*r^2/4 + (r-k)*H := by
  have h : L^2 ≤ 2*L*e+U^2 := by
    by_cases t : L ≤ e
    · nlinarith
    · nlinarith [sq_le_sq' (show -U ≤ L-e by linarith) (show L-e ≤ U by linarith)]
  linarith only [h,cap,mul_nonneg (mul_nonneg hL.le vk) (sq_nonneg (r-2*k))]

end Frankl.BlockLift
