module

public import Frankl.CutCost

/-!
# Interpolation of the class cost between successive powers of two
-/

@[expose] public section
namespace Frankl.Truncation
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b t L x y u v z γ p : ℝ}

/-- Either the interval lies in one linear piece of the capped weights
or its normalized endpoints are precisely 1 and 2. -/
def Regular (t : ℝ) := 0 ≤ t ∧ (t=0 ∨ 2 ≤ 128*t) ∧
  ∀ k : ℕ, t*2^k ≤ 1/2 ∨ t*2^k = 1 ∨ 2 ≤ t*2^k

lemma regular_zero : Regular 0 :=
  ⟨le_rfl,.inl rfl,fun _ => .inl (by norm_num)⟩

lemma regular_pow (r : ℕ) (h : r ≤ 6) : Regular (1/2^r) := by
  refine ⟨by positivity,.inr ?_,?_⟩
  · rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have u := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
    linarith only [u]
  intro k
  rw [div_mul_eq_mul_div,one_mul]
  rcases lt_trichotomy k r with b|b|b
  · left
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have q := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show k+1 ≤ r by omega)
    rw [pow_succ] at q
    linarith only [q]
  · right;left;rw [b,div_self (by positivity)]
  right;right;rw [le_div_iff₀ (by positivity)]
  have q := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show r+1 ≤ k by omega)
  rw [pow_succ'] at q
  exact q

noncomputable def bill (L γ t x y : ℝ) :=
  L-2*min 1 (t*x)+(1-γ*tau (t*x))*y

lemma bill_mono (g : γ ≤ 1) (s : u ≤ v) :
    bill L γ t x u ≤ bill L γ t x v := by
  have q := mul_le_mul g (tau_bounds (t*x)).2 (tau_bounds _).1 zero_le_one
  rw [one_mul] at q
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left s (sub_nonneg.mpr q))

lemma small_bill (h : t*x ≤ 1) (L γ y : ℝ) :
    bill L γ t x y = L-2*t*x+(1-γ)*y := by
  rw [bill,tau,min_eq_right h,min_eq_left (le_max_of_le_left (by linarith : 1 ≤ 2-t*x))]
  ring

lemma middle_bill (l : 1 ≤ t*x) (h : t*x ≤ 2) (L γ y : ℝ) :
    bill L γ t x y = L-2+(1-γ*(2-t*x))*y := by
  rw [bill,tau,min_eq_left l,max_eq_left (sub_nonneg.mpr h),min_eq_right (by linarith)]
  ring

lemma large_bill (h : 2 ≤ t*x) (L γ y : ℝ) :
    bill L γ t x y = L-2+y := by
  rw [bill,tau,min_eq_left (by linarith : 1 ≤ t*x),max_eq_right (sub_nonpos.mpr h),
    min_eq_right zero_le_one]
  ring

theorem chord (r : Regular t) (g : 0 ≤ γ) (s : 0 ≤ a) (u : a ≤ 1) (k : ℕ) :
    bill L γ t ((1+a)*2^k) (k+a) ≤
      (1-a)*bill L γ t (2^k) k + a*bill L γ t (2^(k+1)) (k+1) := by
  have pos : 0 ≤ t*2^k := mul_nonneg r.1 (by positivity)
  have l : t*2^k ≤ t*((1+a)*2^k) := by linarith only [mul_nonneg s pos]
  have h : t*((1+a)*2^k) ≤ t*2^(k+1) := by
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right u pos]
  rcases r.2.2 k with e|e|e
  · have q : t*2^(k+1) ≤ 1 := by rw [pow_succ];linarith only [e]
    rw [small_bill (h.trans q),small_bill (l.trans (h.trans q)),small_bill q,pow_succ]
    exact le_of_eq (by ring)
  · have q : t*2^(k+1) = 2 := by rw [pow_succ];linarith only [e]
    rw [middle_bill (e.ge.trans l) (h.trans q.le),middle_bill e.ge (by linarith),
      middle_bill (by linarith) q.le,q,e,
      show t*((1+a)*2^k)=1+a by linarith only [e,congrArg (a*·) e]]
    linarith only [mul_nonneg (mul_nonneg g s) (sub_nonneg.mpr u)]
  rw [large_bill (e.trans l),large_bill e,large_bill (e.trans (l.trans h))]
  exact le_of_eq (by ring)

lemma tail (r : Regular t) (g : 0 ≤ γ) (s : 128 ≤ x) :
    bill L γ t x (6+x/128) ≤ bill L γ t 128 7+(x-128)/128 := by
  rcases r.2.1 with d|d
  · subst t
    rw [small_bill (by norm_num : (0:ℝ)*x ≤ 1),small_bill (by norm_num : (0:ℝ)*128 ≤ 1)]
    linarith only [mul_nonneg g (sub_nonneg.mpr s)]
  rw [mul_comm] at d
  rw [large_bill (d.trans (mul_le_mul_of_nonneg_left s r.1)),large_bill d]
  linarith

end Frankl.Truncation
