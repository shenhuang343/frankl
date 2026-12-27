module
public import Frankl.BlockLift
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Entropy cost of correcting a transportation table

Natural logarithms enter the divergence and binary logarithms the scores.
-/
@[expose] public section
noncomputable section
namespace Frankl.CouplingCost
open Real Finset

private theorem decrease {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    (t-1)^2 ≤ 2*(t*log t-t+1) := by
  let f := fun x : ℝ => 2*(x*log x-x+1)-(x-1)^2
  have der (x : ℝ) (h : 0 < x) : HasDerivAt f (2*(log x-x+1)) x := by
    have L := hasDerivAt_log h.ne'
    have X := hasDerivAt_id' x
    convert ((((X.mul L).sub X).add_const 1).const_mul 2).sub
      ((X.sub_const 1).pow 2) using 1
    field_simp
    ring
  have mono : AntitoneOn f (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact fun x hx => (der x hx).continuousAt.continuousWithinAt
    · rw [isOpen_Ioi.interior_eq]
      exact fun x hx => (der x hx).differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioi.interior_eq]
      intro x hx
      rw [(der x hx).deriv]
      linarith [log_le_sub_one_of_pos (show 0 < x from hx)]
  have hz : f 1 = 0 := by simp [f]
  have h := mono (show t ∈ Set.Ioi (0:ℝ) from ht)
    (show (1:ℝ) ∈ Set.Ioi 0 from zero_lt_one) hu
  rw [hz] at h
  exact sub_nonneg.mp h

private theorem increase {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    (t-1)^2 ≤ 2*(-log t-1+t) := by
  let f := fun x : ℝ => 2*(-log x-1+x)-(x-1)^2
  have der (x : ℝ) (h : 0 < x) : HasDerivAt f (2*(2-x-x⁻¹)) x := by
    have L := hasDerivAt_log h.ne'
    have X := hasDerivAt_id' x
    convert (((L.neg.sub_const 1).add X).const_mul 2).sub
      ((X.sub_const 1).pow 2) using 1
    ring
  have mono : AntitoneOn f (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact fun x hx => (der x hx).continuousAt.continuousWithinAt
    · rw [isOpen_Ioi.interior_eq]
      exact fun x hx => (der x hx).differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioi.interior_eq]
      intro x hx
      rw [(der x hx).deriv]
      have t0 : 0 < x := hx
      apply le_of_mul_le_mul_left _ t0
      field_simp
      nlinarith [sq_nonneg (x-1)]
  have hz : f 1 = 0 := by simp [f]
  have h := mono (show t ∈ Set.Ioi (0:ℝ) from ht)
    (show (1:ℝ) ∈ Set.Ioi 0 from zero_lt_one) hu
  rw [hz] at h
  exact sub_nonneg.mp h

theorem divergence {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    (p-q)^2 / max p q ≤ 2 * (q*log (q/p)-q+p) := by
  rcases hq.eq_or_lt with hz | hq
  · subst q
    rw [max_eq_left hp.le]
    field_simp
    nlinarith
  rcases le_total q p with h|h
  · rw [max_eq_left h]
    have b := decrease (div_pos hq hp) ((div_le_one hp).mpr h)
    field_simp at b ⊢
    nlinarith only [b]
  · rw [max_eq_right h]
    have b := increase (div_pos hp hq) ((div_le_one hq).mpr h)
    rw [← inv_div,log_inv] at b
    field_simp at b ⊢
    nlinarith only [b]

/-- Entropy lost when a mass r is removed from a cell of mass p. -/
theorem remove_mass {p r : ℝ} (hp : 0 < p) (_hr : 0 ≤ r) (h : r ≤ p) :
    -p*log p + (p-r)*log (p-r) ≤ -r*log p-r+r^2/p := by
  rcases h.eq_or_lt with h | h
  · subst r
    simp
    field_simp
    ring_nf
    exact le_rfl
  have ht := sub_pos.mpr h
  have k := log_le_sub_one_of_pos (div_pos ht hp)
  rw [log_div ht.ne' hp.ne'] at k
  field_simp at k ⊢
  linarith only [mul_le_mul_of_nonneg_left k ht.le]

/-- Natural-log loss from adding s to a cell, in a subprobability. -/
theorem add_mass {p s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) (h : p+s ≤ 1) :
    -p*log p + (p+s)*log (p+s) ≤ s := by
  rcases hp.eq_or_lt with hz | hp
  · subst p
    have hl := log_nonpos hs (show s ≤ 1 by linarith)
    simp only [neg_zero,zero_mul,zero_add]
    exact (mul_nonpos_of_nonneg_of_nonpos hs hl).trans hs
  have t : 0 < p+s := by linarith
  have b := log_le_sub_one_of_pos (div_pos t hp)
  rw [log_div t.ne' hp.ne'] at b
  have c := mul_le_mul_of_nonneg_left b hp.le
  field_simp at c
  linarith only [c, mul_nonpos_of_nonneg_of_nonpos hs (log_nonpos t.le h)]



private theorem price_constant :
    6*log 2 + 4/exp 1 ≤ exp 1*(544/125)*(log 2)^2 := by
  have a : 4 / exp 1 ≤ 4 / (2.718:ℝ) := by
    gcongr
    linarith [exp_one_gt_d9]
  have b : (0.693:ℝ)^2 ≤ (log 2)^2 := by
    gcongr
    linarith [log_two_gt_d9]
  have k := mul_le_mul (show (2.718:ℝ) ≤ exp 1 by linarith [exp_one_gt_d9])
    b (by norm_num) (exp_pos 1).le
  linarith only [a,k,log_two_lt_d9]

private theorem decay {t : ℝ} (ht : 0 ≤ t) :
    t*(t+6*log 2) ≤ exp t*(544/125)*(log 2)^2 := by
  have ha : t ≤ exp (t-1) := by linarith [add_one_le_exp (t-1)]
  have hb : t/2 ≤ exp (t/2-1) := by linarith [add_one_le_exp (t/2-1)]
  have hc := mul_self_le_mul_self (by linarith : 0 ≤ t/2) hb
  rw [← exp_add,show t/2-1+(t/2-1) = (t-1)-1 by ring,exp_sub] at hc
  have hl : 0 ≤ log 2 := by linarith [log_two_gt_d9]
  have he := mul_le_mul_of_nonneg_left price_constant (exp_pos (t-1)).le
  rw [mul_add,show exp (t-1)*(4/exp 1)=4*(exp (t-1)/exp 1) by ring,
      ← mul_assoc (exp (t-1)) (exp 1*(544/125)),
      ← mul_assoc (exp (t-1)) (exp 1),← exp_add,sub_add_cancel] at he
  linarith only [he,hc,mul_le_mul_of_nonneg_left ha hl]

/-- Score f for an output cell of mass p with c = 2^(number of set bits).
The estimate is uniform even when the cell is arbitrarily rare. -/
theorem output_score {p c f : ℝ} (hp : 0 < p) (hc : 0 < c)
    (hf : 0 ≤ f) (eq : f*log 2 = log (c/p)) :
    p*(f-3)^2 ≤ 9*p+(17/250)*c := by
  rcases le_total f 6 with h|h
  · linarith only [mul_nonneg (mul_nonneg hp.le hf) (sub_nonneg.mpr h),hc]
  set t := (f-6)*log 2
  have hl : 0 < log 2 := by linarith [log_two_gt_d9]
  have ht : 0 ≤ t := mul_nonneg (sub_nonneg.mpr h) hl.le
  have e : p*exp t=c/64 := by
    rw [show t=log (c/p)-6*log 2 by unfold t; linarith,
        exp_sub, exp_log (div_pos hc hp)]
    have hw : exp (6*log 2) = 64 := by
      rw [show (6:ℝ)=↑(6:ℕ) by norm_num,exp_natCast_mul,exp_log (by norm_num : (0:ℝ)<2)]
      norm_num
    rw [hw]
    field_simp
  have b := mul_le_mul_of_nonneg_left (decay ht) hp.le
  rw [← mul_assoc p (exp t*(544/125)),← mul_assoc p (exp t),e] at b
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl)
  unfold t at b
  linarith only [b]

variable {I : Type*} [Fintype I]

theorem weighted_square (x y w : I → ℝ) (hw : ∀ i, 0 < w i) :
    (∑ i, x i * y i)^2 ≤ (∑ i, x i ^ 2 / w i) * ∑ i, w i * y i ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset I)
    (fun i => x i / √(w i)) (fun i => √(w i) * y i)
  have b (i : I) : x i / √(w i) * (√(w i) * y i) = x i * y i := by
    rw [← mul_assoc,div_mul_cancel₀ _ (sqrt_pos_of_pos (hw i)).ne']
  simp only [b,div_pow,mul_pow,sq_sqrt (hw _).le] at h
  exact h

/-- Center the deletion cost by three. On an atom whose mass increased, g is zero. -/
theorem correction (p q g : I → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 ≤ q i)
    (mass : ∑ i, p i = ∑ i, q i)
    (added : ∀ i, p i < q i → g i = 0) :
    (∑ i, (p i-q i) * g i)^2 ≤ 2*(∑ i, q i * log (q i / p i)) *
      ((∑ i, p i*(g i-3)^2) + 9*∑ i, max (q i-p i) 0) := by
  have hw (i : I) : 0 < max (p i) (q i) := (hp i).trans_le (le_max_left _ _)
  have h := weighted_square (fun i => p i - q i) (fun i => g i-3)
    (fun i => max (p i) (q i)) hw
  have cen : (∑ i, (p i-q i)*(g i-3)) = ∑ i, (p i-q i)*g i := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, mass, sub_self,zero_mul,sub_zero]
  rw [cen] at h
  have sc : (∑ i, max (p i) (q i) * (g i-3)^2) =
      (∑ i, p i*(g i-3)^2) + 9*∑ i, max (q i-p i) 0 := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases le_or_gt (q i) (p i) with j|j
    · rw [max_eq_left j,max_eq_right (sub_nonpos.mpr j)]
      ring
    · rw [max_eq_right j.le,max_eq_left (sub_nonneg.mpr j.le),added i j]
      ring
  rw [← sc]
  apply h.trans
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
  have d := sum_le_sum (s := univ) (fun i _ => divergence (hp i) (hq i))
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,mass,sub_add_cancel] at d
  exact d

end Frankl.CouplingCost
