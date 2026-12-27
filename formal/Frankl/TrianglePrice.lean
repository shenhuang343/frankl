module

public import Frankl.TriangleCondition

/-!
# Signs in the weighted three-column comparison

Each edge d is priced with its two opposite neighbours e,f.
The linear correction can absorb any fraction of the negative part
of U in [0,1]. The positive part has a different multiplier.
-/

@[expose] public section
noncomputable section
namespace Frankl.Triangle
open Real

structure Price where
  V : ℝ
  m : ℝ
  r : ℝ
  t : ℝ
  C : ℝ
  eps : ℝ
  a : ℝ
  hV : 0 < V
  hm : m < V
  hr : 0 ≤ r
  ht : 0 < t
  hb : 0 < 2-t*r
  ha : 0 ≤ a
  ha1 : a ≤ 1

namespace Price

variable (P : Price)

def g (d : ℝ) := d * max (d-P.C) 0
def n (d : ℝ) := d * max (P.C-d) 0
def R (x d : ℝ) := (2-P.t*P.r)*x*P.g d + P.t*d*x^2
def U (x d : ℝ) := P.g d*(P.g d+P.eps) - P.R x d
def h (x d : ℝ) := max (-P.U x d) 0
def weight (x d : ℝ) := max (P.U x d) 0 / (lower P.V P.m d-d)
def D (d e f : ℝ) := (e+f-d) / (lower P.V P.m d-d)

def edge (x d e f : ℝ) :=
  P.g d * (P.g e+P.g f) - P.R x d +
    P.weight x d * (e+f-lower P.V P.m d) - (2+P.t*P.r)*x*P.n d

def split (b x d e f : ℝ) :=
  P.g d * (P.g e+P.g f-P.g d-P.eps) + (1-b)*min (P.U x d) 0 +
    P.D d e f*max (P.U x d) 0 - (2+P.t*P.r)*x*P.n d

variable {d e f x y b : ℝ}

lemma g_pos (hd : 0 ≤ d) : 0 ≤ P.g d := mul_nonneg hd (le_max_right _ _)
lemma n_pos (hd : 0 ≤ d) : 0 ≤ P.n d := mul_nonneg hd (le_max_right _ _)

lemma g_sub_n (d : ℝ) : P.g d-P.n d = d^2-P.C*d := by
  unfold g n
  rcases le_total d P.C with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring
  rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
  ring

lemma scale_pos : 0 < 2+P.t*P.r := by
  linarith only [mul_nonneg P.ht.le P.hr]

lemma U_anti (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : x ≤ y) : P.U y d ≤ P.U x d := by
  apply sub_le_sub_left
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy P.hb.le) (P.g_pos hd))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hy _) (mul_nonneg P.ht.le hd))

lemma h_mono (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : x ≤ y) : P.h x d ≤ P.h y d :=
  max_le_max (neg_le_neg (P.U_anti hd hx hy)) le_rfl

lemma weight_pos (x : ℝ) (hd : d < 2*P.m) : 0 ≤ P.weight x d :=
  div_nonneg (le_max_right _ _) (sub_nonneg.mpr (gap_pos P.hm hd).le)

lemma expand (b x d e f : ℝ) (hd : d < 2*P.m) :
    P.edge x d e f + b*P.h x d = P.split b x d e f := by
  have hn := (sub_pos.mpr (gap_pos P.hm hd)).ne'
  have h1 : max (-P.U x d) 0 = -min (P.U x d) 0 := by
    rcases le_total (P.U x d) 0 with h|h
    · rw [min_eq_left h,max_eq_left (neg_nonneg.mpr h)]
    rw [min_eq_right h,max_eq_right (neg_nonpos.mpr h),neg_zero]
  have h2 : max (P.U x d) 0 + min (P.U x d) 0 = P.U x d := by
    rw [max_add_min,add_zero]
  have h3 : P.weight x d * (e+f-lower P.V P.m d) =
      P.D d e f*max (P.U x d) 0 - max (P.U x d) 0 := by
    unfold weight D
    field_simp
    ring
  unfold edge split h
  rw [h1,h3]
  have h4 : P.U x d = P.g d*(P.g d+P.eps) - P.R x d := rfl
  linarith only [h2,h4]

lemma split_anti (hd : 0 ≤ d) (hd' : d < 2*P.m)
    (he : d ≤ e+f) (hb : b ≤ 1) (hx : 0 ≤ x) (hy : x ≤ y) :
    P.split b y d e f ≤ P.split b x d e f := by
  have hD : 0 ≤ P.D d e f := div_nonneg (sub_nonneg.mpr he)
    (sub_nonneg.mpr (gap_pos P.hm hd').le)
  have hU := P.U_anti hd hx hy
  exact sub_le_sub
    (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (min_le_min hU le_rfl) (sub_nonneg.mpr hb)))
      (mul_le_mul_of_nonneg_left (max_le_max hU le_rfl) hD))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy P.scale_pos.le) (P.n_pos hd))

lemma edge_anti (hd : 0 ≤ d) (hd' : d < 2*P.m)
    (he : d ≤ e+f) (hx : 0 ≤ x) (hy : x ≤ y) :
    P.edge y d e f ≤ P.edge x d e f := by
  simpa only [← P.expand 0 _ _ _ _ hd',zero_mul,add_zero] using
    P.split_anti hd hd' he zero_le_one hx hy

end Price
end Frankl.Triangle
