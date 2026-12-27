module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Two posterior samples from a common finite record

All masses are real. A zero mass contributes zero. Every use of log-sum
assumes absolute continuity, including for unnormalized reference masses.
-/

@[expose] public section
noncomputable section
namespace Frankl.Information
open Finset Real

variable {I J : Type*} [Fintype I] [Fintype J]

def term (x y : ℝ) : ℝ := x * (log x - log y)

lemma term_ge_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < x → 0 < y) : x-y ≤ term x y := by
  rcases hx.eq_or_lt with h|h
  · simp [← h, term, hy]
  have i := hs h
  have l := log_le_sub_one_of_pos (div_pos i h)
  rw [log_div i.ne' h.ne'] at l
  have p := mul_le_mul_of_nonneg_left l hx
  rw [mul_sub x (y/x) 1, mul_div_cancel₀ _ h.ne', mul_one] at p
  unfold term
  linarith

/-- A tangent comparison at a fixed ratio of total masses. -/
lemma tangent {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a) (hb : 0 < b)
    (hs : 0 < x → 0 < y) :
    x - a*y/b + x*(log a - log b) ≤ term x y := by
  have h := term_ge_sub hx (show 0 ≤ a*y/b by positivity)
    (fun ht => div_pos (mul_pos ha (hs ht)) hb)
  rcases hx.eq_or_lt with u|u
  · simpa [← u, term] using h
  unfold term at *
  rw [log_div (mul_pos ha (hs u)).ne' hb.ne', log_mul ha.ne' (hs u).ne'] at h
  linarith

/-- Finite log-sum for unnormalized masses. No strict positivity of the
first argument is assumed, even at the level of total masses. -/
theorem log_sum {p q : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hs : ∀ i, 0 < p i → 0 < q i) :
    term (∑ i, p i) (∑ i, q i) ≤ ∑ i, term (p i) (q i) := by
  have p0 := sum_nonneg (s := univ) (fun i _ => hp i)
  have q0 := sum_nonneg (s := univ) (fun i _ => hq i)
  rcases p0.eq_or_lt with hz|h
  · have he := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => hp i)).mp hz.symm
    have hzero (i : I) := he i (mem_univ i)
    simp [hzero, term]
  have hb : 0 < ∑ i, q i := by
    by_contra! hn
    have h1 := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => hq i)).mp
      (le_antisymm hn q0)
    have h2 (i : I) : p i = 0 := by
      apply le_antisymm _ (hp i)
      exact le_of_not_gt (fun hpos => (hs i hpos).ne' (h1 i (mem_univ i)))
    simp [h2] at h
  have k := sum_le_sum (s := univ) (fun i _ => tangent (hp i) (hq i) h hb (hs i))
  rw [sum_add_distrib, sum_sub_distrib, ← sum_div, ← mul_sum, ← sum_mul,
      mul_div_cancel_right₀ _ hb.ne', sub_self, zero_add] at k
  exact k

theorem gibbs {p q : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    0 ≤ ∑ i, term (p i) (q i) := by
  have h := log_sum hp (fun i => (hq i).le) (fun i _ => hq i)
  simpa [hp1, hq1, term] using h

/-- A version of the variational bound with exp(f)-1 as the penalty. -/
theorem variational {p q : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) (f : I → ℝ) :
    (∑ i, p i * f i) - (∑ i, q i*(exp (f i)-1)) ≤
    ∑ i, term (p i) (q i) := by
  have hh (i : I) :
      p i * f i - q i*(exp (f i)-1) ≤ term (p i) (q i) + q i - p i := by
    have h := term_ge_sub (hp i) (mul_pos (hq i) (exp_pos (f i))).le
      (fun _ => mul_pos (hq i) (exp_pos (f i)))
    unfold term at *
    rw [log_mul (hq i).ne' (exp_pos _).ne', log_exp] at h
    linarith
  have t := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, hp1, hq1, add_sub_cancel_right] at t
  exact t

/-- Marginalizing a common record does not increase the divergence. The right
side is the negative divergence of the record law from its reference. -/
theorem discard_record {R : I → J → ℝ} {ν μ : J → ℝ}
    (hr : ∀ i z, 0 ≤ R i z) (hν : ∀ z, ∑ i, R i z = ν z) (hμ : ∀ z, 0 < μ z) :
    (∑ i, term (∑ z, R i z) (∑ z, R i z * ν z / μ z)) +
      (∑ z, term (ν z) (μ z)) ≤ 0 := by
  have posν (i : I) (z : J) (h : 0 < R i z) : 0 < ν z := by
    rw [← hν]
    exact h.trans_le (single_le_sum (f := fun k => R k z) (fun k _ => hr k z) (mem_univ i))
  have nonnegν (z : J) : 0 ≤ ν z := by
    rw [← hν]
    exact sum_nonneg (fun k _ => hr k z)
  have point (i : I) (z : J) :
      term (R i z) (R i z * ν z / μ z) = -(R i z * (log (ν z) - log (μ z))) := by
    rcases (hr i z).eq_or_lt with h|h
    · simp [← h, term]
    have hn := posν i z h
    rw [term, log_div (mul_pos h hn).ne' (hμ z).ne', log_mul h.ne' hn.ne']
    ring
  have step (i : I) :
      term (∑ z, R i z) (∑ z, R i z * ν z / μ z) ≤
      ∑ z, -(R i z * (log (ν z) - log (μ z))) := by
    have h := log_sum (hr i) (q := fun z => R i z * ν z / μ z)
      (fun z => div_nonneg (mul_nonneg (hr i z) (nonnegν z)) (hμ z).le)
      (fun z h => div_pos (mul_pos h (posν i z h)) (hμ z))
    simpa only [point] using h
  have hh := sum_le_sum (s := univ) (fun i _ => step i)
  rw [sum_comm (f := fun i z => -(R i z * (log (ν z) - log (μ z))))] at hh
  simp only [sum_neg_distrib, ← sum_mul, hν] at hh
  unfold term at *
  linarith only [hh]

/-- Law of the observable mark when the input has law p. -/
def signal (p : I → ℝ) (W : I → J → ℝ) (z : J) : ℝ :=
  ∑ a, p a * W a z

/-- Joint mass of two posterior samples and their common mark.
An impossible mark contributes zero because division by zero is zero in ℝ. -/
def joint (p : I → ℝ) (W : I → J → ℝ) (u : I × I) (z : J) : ℝ :=
  (p u.1 * W u.1 z) * (p u.2 * W u.2 z) / signal p W z

def returned (p : I → ℝ) (W : I → J → ℝ) (u : I × I) : ℝ :=
  ∑ z, joint p W u z

def overlap (W : I → J → ℝ) (μ : J → ℝ) (u : I × I) : ℝ :=
  ∑ z, W u.1 z * W u.2 z / μ z

variable {p : I → ℝ} {W : I → J → ℝ}
  (hp : ∀ i, 0 ≤ p i) (hW : ∀ i z, 0 ≤ W i z)

omit [Fintype J] in
include hp hW in
lemma joint_sum_right (a : I) (z : J) :
    (∑ b, joint p W (a,b) z) = p a * W a z := by
  have h : p a * W a z ≤ signal p W z :=
    single_le_sum (f := fun i => p i * W i z)
      (fun i _ => mul_nonneg (hp i) (hW i z)) (mem_univ a)
  simp only [joint, ← sum_div, ← mul_sum]
  change p a * W a z * signal p W z / signal p W z = _
  by_cases hz : signal p W z = 0
  · rw [hz] at h
    simp [hz, le_antisymm h (mul_nonneg (hp a) (hW a z))]
  rw [mul_div_cancel_right₀ _ hz]

include hp hW in
theorem returned_marginal (h1 : ∀ a, ∑ z, W a z = 1) (a : I) :
    ∑ b, returned p W (a,b) = p a := by
  unfold returned
  rw [sum_comm]
  simp only [joint_sum_right hp hW, ← mul_sum, h1, mul_one]

theorem returned_symm (a b : I) : returned p W (a,b) = returned p W (b,a) := by
  unfold returned
  apply sum_congr rfl
  intro z _
  exact congrArg (· / signal p W z) (mul_comm _ _)

omit [Fintype J] in
include hp hW in
lemma joint_signal (z : J) : (∑ u : I × I, joint p W u z) = signal p W z := by
  rw [Fintype.sum_prod_type]
  simp only [joint_sum_right hp hW]
  rfl

include hp hW in
lemma joint_scale (μ : J → ℝ) (u : I × I) :
    (∑ z, joint p W u z * signal p W z / μ z) = p u.1 * p u.2 * overlap W μ u := by
  unfold overlap
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  by_cases hz : signal p W z = 0
  · have h : p u.1 * W u.1 z ≤ signal p W z :=
      single_le_sum (f := fun i => p i * W i z)
        (fun i _ => mul_nonneg (hp i) (hW i z)) (mem_univ u.1)
    rw [hz] at h
    have hz' := le_antisymm h (mul_nonneg (hp u.1) (hW u.1 z))
    rw [hz, mul_zero, zero_div, ← mul_div_assoc]
    have hh : p u.1 * p u.2 * (W u.1 z * W u.2 z) =
        p u.1 * W u.1 z * (p u.2 * W u.2 z) := by ring
    rw [hh, hz', zero_mul, zero_div]
  rw [joint, div_mul_cancel₀ _ hz, ← mul_div_assoc]
  ring

lemma term_scale {x y k : ℝ} (hk : 0 < k) (hs : y = 0 → x = 0) :
    term x (y*k) = term x y - x*log k := by
  by_cases hz : y = 0
  · simp [term, hs hz]
  rw [term, term, log_mul hz hk.ne']
  ring

lemma unsupported {a b : ℝ} (h : a*b = 0) (s t d : ℝ) :
    a*s*(b*t)/d = 0 := by
  rw [show a*s*(b*t) = a*b*(s*t) by ring, h, zero_mul, zero_div]

include hp hW in
/-- The mutual information of the two samples plus the divergence of the
mark distribution from μ is bounded by the mean log overlap. This is (E1)
with the flags and original union fixed. Only the positive overlap
assumption is needed on the kernel, not positivity of each channel entry. -/
theorem mark_bound {μ : J → ℝ} (hμ : ∀ z, 0 < μ z) (hov : ∀ u, 0 < overlap W μ u) :
    (∑ u : I × I, term (returned p W u) (p u.1 * p u.2)) +
      (∑ z, term (signal p W z) (μ z)) ≤
    ∑ u, returned p W u * log (overlap W μ u) := by
  have nonneg (u : I × I) (z : J) : 0 ≤ joint p W u z :=
    div_nonneg (mul_nonneg (mul_nonneg (hp _) (hW _ _)) (mul_nonneg (hp _) (hW _ _)))
      (sum_nonneg (fun i _ => mul_nonneg (hp i) (hW i z)))
  have zero (u : I × I) (h : p u.1 * p u.2 = 0) : returned p W u = 0 := by
    exact sum_eq_zero (fun z _ => unsupported h _ _ _)
  have h := discard_record nonneg (joint_signal hp hW) hμ
  have step (u : I × I) :
      term (∑ z, joint p W u z) (∑ z, joint p W u z * signal p W z / μ z) =
      term (returned p W u) (p u.1*p u.2) - returned p W u * log (overlap W μ u) := by
    rw [joint_scale hp hW]
    exact term_scale (hov u) (zero u)
  simp only [step, sum_sub_distrib] at h
  linarith only [h]

include hp hW in
/-- The form used in the manuscript, under actual probability normalizations. -/
theorem mutual_le_log_overlap {μ : J → ℝ} (hμ : ∀ z, 0 < μ z)
    (hov : ∀ u, 0 < overlap W μ u)
    (hp1 : ∑ i, p i = 1) (hw1 : ∀ i, ∑ z, W i z = 1) (hm1 : ∑ z, μ z = 1) :
    (∑ u : I × I, term (returned p W u) (p u.1 * p u.2)) ≤
    ∑ u, returned p W u * log (overlap W μ u) := by
  have hs (z : J) : 0 ≤ signal p W z :=
    sum_nonneg (fun i _ => mul_nonneg (hp i) (hW i z))
  have hs1 : (∑ z, signal p W z) = 1 := by
    unfold signal
    rw [sum_comm]
    simp only [← mul_sum, hw1, mul_one, hp1]
  exact (le_add_of_nonneg_right (gibbs hs hμ hs1 hm1)).trans (mark_bound hp hW hμ hov)


/-- Shannon entropy in nats. -/
def entropy (m : I → ℝ) : ℝ := -(∑ i, m i * log (m i))

include hp hW in
/-- Both marginals of a return pair are the original law p. -/
theorem mutual_eq_entropy (h1 : ∀ a, ∑ z, W a z = 1) :
    (∑ u : I × I, term (returned p W u) (p u.1 * p u.2)) =
    2 * entropy p - entropy (returned p W) := by
  have first (a : I) :
      ∑ b, returned p W (a,b) * log (p a) = p a * log (p a) := by
    rw [← sum_mul, returned_marginal hp hW h1]
  have second (b : I) :
      ∑ a, returned p W (a,b) * log (p b) = p b * log (p b) := by
    rw [← sum_mul]
    have hc : (∑ a, returned p W (a,b)) = p b := by
      calc
        _ = ∑ a, returned p W (b,a) := sum_congr rfl (fun a _ => returned_symm a b)
        _ = p b := returned_marginal hp hW h1 b
    rw [hc]
  have expand (u : I × I) :
      term (returned p W u) (p u.1 * p u.2) =
      returned p W u * log (returned p W u) - returned p W u * log (p u.1)
        - returned p W u * log (p u.2) := by
    by_cases h : p u.1 * p u.2 = 0
    · have hz : returned p W u = 0 := sum_eq_zero (fun z _ => unsupported h _ _ _)
      simp [hz, term]
    have h₁ : p u.1 ≠ 0 := left_ne_zero_of_mul h
    have h₂ : p u.2 ≠ 0 := right_ne_zero_of_mul h
    rw [term, log_mul h₁ h₂]
    ring
  have hfinal : (∑ u : I × I, returned p W u * log (p u.2)) =
      ∑ b, p b * log (p b) := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [second]
  have hinit : (∑ u : I × I, returned p W u * log (p u.1)) =
      ∑ a, p a * log (p a) := by
    rw [Fintype.sum_prod_type]
    simp only [first]
  simp only [expand, sum_sub_distrib, hinit, hfinal, entropy]
  ring

include hp hW in
/-- Conditional form, with public choices, flags and the union fixed. -/
theorem entropy_bound {μ : J → ℝ} (hμ : ∀ z, 0 < μ z)
    (hov : ∀ u, 0 < overlap W μ u) (h1 : ∀ a, ∑ z, W a z = 1) :
    2*entropy p + (∑ z, term (signal p W z) (μ z)) ≤
    entropy (returned p W) + ∑ u, returned p W u * log (overlap W μ u) := by
  have h := mark_bound hp hW hμ hov
  rw [mutual_eq_entropy hp hW h1] at h
  linarith only [h]

end Frankl.Information
