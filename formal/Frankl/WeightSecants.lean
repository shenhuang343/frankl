module

public import Frankl.HalfProfile
public import Frankl.NearAverage

/-!
# Convex secants for the mass increase in one split
-/

@[expose] public section
namespace Frankl.ConeGap
open Finset LocalWeights AverageGap Real CommonBinary

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {a b q x y s t m : ℝ}

lemma log_prod (hx : 0 < x) (hy : 0 < y) : lg (x*y) = lg x + lg y := by
  rw [lg,log_mul hx.ne' hy.ne',add_div]
  rfl

lemma log_dyadic (k : ℕ) : lg (2^k) = k := by
  rw [lg,log_pow,mul_div_cancel_right₀ _ ln.ne']

/-- An unnormalized upper chord of the convex function x log₂ x. -/
lemma chord_bound (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) (ht : 0 ≤ t) (p : 0 < s+t)
    (c : s*x+t*y=(s+t)*m) :
    (s+t)*(m*lg m) ≤ s*(x*lg x)+t*(y*lg y) := by
  have z := convexOn_mul_log.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy)
    (div_nonneg hs p.le) (div_nonneg ht p.le) (by rw [← add_div,div_self p.ne'])
  simp only [smul_eq_mul] at z
  rw [show s/(s+t)*x+t/(s+t)*y=m by field_simp; linarith only [c]] at z
  have u := mul_le_mul_of_nonneg_left z p.le
  rw [mul_add,← mul_assoc (s+t) (s/(s+t)),← mul_assoc (s+t) (t/(s+t)),
    mul_div_cancel₀ _ p.ne',mul_div_cancel₀ _ p.ne'] at u
  unfold lg
  simp only [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right u ln.le

lemma power_chord {k : ℕ} (lo : 2^k ≤ b) (hi : b ≤ 2*2^k) :
    b * lg b ≤ k*b + 2*(b-2^k) := by
  have p : 0 < (2:ℝ)^k := by positivity
  have z := chord_bound (x:=2^k) (y:=2^(k+1)) p.le (by positivity)
    (s:=2*2^k-b) (t:=b-2^k) (by linarith) (by linarith) (by linarith)
    (m:=b) (by rw [pow_succ]; ring)
  rw [log_dyadic,log_dyadic,pow_succ] at z
  push_cast at z
  apply le_of_mul_le_mul_left _ p
  linarith only [z]



lemma shift (ha : 0 ≤ a) (hb : 0 < b) (hq : a ≤ q) :
    (a+b)*lg (a+b) - a*lg a ≤ (q+b)*lg (q+b) - q*lg q := by
  have x := chord_bound ha (y:=q+b) (by linarith) (sub_nonneg.mpr hq) hb.le
    (by linarith) (m:=a+b) (by ring)
  have y := chord_bound ha (y:=q+b) (by linarith) hb.le (sub_nonneg.mpr hq)
    (by linarith) (m:=q) (by ring)
  apply le_of_mul_le_mul_left _ (show 0 < q-a+b by linarith)
  linarith only [x,y]

/-- Entropy of the split when the larger parameter dominates three times the upper face. -/
lemma charge (ha : 0 ≤ a) (hb : 0 < b) (hq : a ≤ q) (size : 3*b ≤ q) :
    (a+b)*lg (a+b) - a*lg a ≤ b*lg q + 4*b*(2-lg 3) := by
  have h := chord_bound (x:=q) (y:=q*(4/3)) (by linarith) (by linarith)
    (s:=q-3*b) (t:=3*b) (by linarith) (by linarith) (by linarith)
    (m:=q+b) (by ring)
  have p : 0 < q := by linarith
  have t : lg (4/3) = 2-lg 3 := by
    have u := log_width 2 (m:=3) (by norm_num)
    norm_num at u
    exact u
  rw [log_prod p (by norm_num),t] at h
  apply (shift ha hb hq).trans
  apply le_of_mul_le_mul_left _ p
  linarith only [h]

noncomputable def delta := 3/2 * lg 3 - 4/3

theorem delta_bounds : 25/24 ≤ delta ∧ delta ≤ 7/6 := by
  have a := EdgeStability.rate_lower
  have b := EdgeStability.rate_upper
  rw [EdgeStability.expression] at a b
  unfold delta
  constructor <;> linarith

theorem add_face {w : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hq : a ≤ q)
    (size : 3*b ≤ q)
    (cost : b*lg b/2+5*b/3+b*(lg q-lg (3*b))/2 ≤ w) :
    ((a+b)*lg (a+b)-a*lg a)/2 + delta*b ≤ w + b := by
  have x := charge ha hb hq size
  rw [log_prod (by norm_num) hb] at cost
  unfold delta
  linarith only [cost,x]


end Frankl.ConeGap
