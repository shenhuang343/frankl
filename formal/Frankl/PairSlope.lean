module

public import Frankl.PairedRows

/-!
# Quadratic test for a linear consequence of the two-face inequality
-/

@[expose] public section
namespace Frankl.AdjacentGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def ell : ℝ := 1 / log 2

lemma ell_range : 144269/100000 ≤ ell ∧ ell ≤ 14427/10000 := by
  unfold ell
  rw [le_div_iff₀ ln,div_le_iff₀ ln]
  constructor <;> linarith only [log_two_gt_d9,log_two_lt_d9]

lemma ell_pos : 0 < ell := by linarith only [ell_range.1]

variable {x y t k q u v a s : ℝ}

lemma tangent (p : 0 < x) (w : 0 < y) :
    ell*(x-y) ≤ x*(lg x-lg y) := by
  have h := log_le_sub_one_of_pos (div_pos w p)
  rw [log_div w.ne' p.ne'] at h
  have g := mul_le_mul_of_nonneg_left h p.le
  rw [mul_sub x (y/x),mul_div_cancel₀ _ p.ne'] at g
  unfold ell lg
  have c := ln
  field_simp
  linarith only [g]

lemma monotone (p : 0 < x) (w : x ≤ y) : lg x ≤ lg y :=
  div_le_div_of_nonneg_right (log_le_log p w) ln.le

noncomputable def diagonal (t : ℝ) :=
  7/2*t+(2-t)*lg t-(1-t)*lg (1-t)

lemma first_log (ht : 0 < t) (p : 0 < x) (h : t-k*(y-t) ≤ x) (b : 0 ≤ k)
    (w : t ≤ y) (u₀ : 0 < u) (u₁ : u ≤ x) :
    -ell*k*(y-t) ≤ u*(lg x-lg t) := by
  have e := ell_pos
  rcases le_total (lg x) (lg t) with z|z
  · linarith only [tangent p ht,mul_le_mul_of_nonneg_left h e.le,
      mul_le_mul_of_nonpos_right u₁ (sub_nonpos.mpr z)]
  rw [neg_mul,neg_mul]
  exact (neg_nonpos.mpr (mul_nonneg (mul_nonneg e.le b) (sub_nonneg.mpr w))).trans
    (mul_nonneg u₀.le (sub_nonneg.mpr z))

lemma last_log (w : t ≤ y) (hi : y ≤ 1) (l : a ≤ t) (b : t < 1) :
    (1-y)*(ell/(1-a))*(y-t) ≤ (1-y)*(lg (1-t)-lg (1-y)) := by
  rcases hi.eq_or_lt with d|d
  · simp only [d,sub_self,zero_mul,le_refl]
  have z : 0 < 1-t := sub_pos.mpr b
  have v : ell/(1-a) ≤ ell/(1-t) :=
    div_le_div_of_nonneg_left ell_pos.le z (sub_le_sub_left l 1)
  have u := tangent z (sub_pos.mpr d)
  have q : ell/(1-t)*(y-t) ≤ lg (1-t)-lg (1-y) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ z]
    linarith only [u]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right v (sub_nonneg.mpr w)).trans q) (sub_nonneg.mpr hi)

lemma saturation (p : 0 < x) (ht : 0 < t) (b : t < 1) (w : t ≤ y) (hi : y ≤ 1)
    (l : a ≤ t) (h : t-k*(y-t) ≤ x) (m : 0 ≤ k) (u₀ : 0 < u) (u₁ : u ≤ x)
    (cost : 0 ≤ (3/2-2*k+lg (1-t)-lg t+ell)*u+
      (1-y)*(ell/(1-a)*u-2*ell*k)) :
    diagonal t ≤ expression x y := by
  have g := first_log ht p h m w u₀ u₁
  have e := last_log w hi l b
  have f := tangent (ht.trans_le w) ht
  unfold diagonal expression
  apply le_of_mul_le_mul_left _ u₀
  linarith only [mul_le_mul_of_nonneg_left h u₀.le,
    mul_le_mul_of_nonneg_left f u₀.le,mul_le_mul_of_nonneg_left e u₀.le,
    mul_le_mul_of_nonneg_left g (sub_nonneg.mpr hi),
    mul_nonneg (sub_nonneg.mpr w) cost]



lemma quadratic {p c : ℝ} (p₀ : 0 ≤ p) (c₀ : 0 < c)
    (check : 0 ≤ q ∨ q^2 ≤ 4*c*p) (v₀ : 0 ≤ v) : 0 ≤ p+q*v+c*v^2 := by
  rcases check with h|h
  · positivity
  apply nonneg_of_mul_nonneg_right _ c₀
  nlinarith only [h,sq_nonneg (2*c*v+q)]

structure Slope (a b L k R : ℝ) : Prop where
  left : 0 < a
  wide : a ≤ b
  short : b < 1
  nonneg : 0 ≤ k
  eq : L = k/(1+k)
  logarithm : lg (b/(1-b)) ≤ R
  positive : 0 < a-k*(1-a)
  test : let g := 3/2-2*k-R+144269/100000
         let u := a-k*(1-a)
         let h := 144269/100000/(1-a)
         let p := g*u
         let q := g*k+h*u-2*(14427/10000)*k
         let c := h*k
         0 ≤ p ∧ 0 < c ∧ (0 ≤ q ∨ q^2 ≤ 4*c*p)

variable {b R L : ℝ}

lemma Slope.lower (z : Slope a b L k R) (r : 0 ≤ v) :
    0 ≤ (3/2-2*k-R+144269/100000)*(a-k*(1-a)+k*v)
      + v*(144269/100000/(1-a)*(a-k*(1-a)+k*v)-2*(14427/10000)*k) := by
  obtain ⟨p,c,g⟩ := z.test
  have e := quadratic p c g r
  linarith only [e]

lemma Slope.budget (z : Slope a b L k R) (l : a ≤ t) (h : t ≤ b) (r : 0 ≤ v) :
    0 ≤ (3/2-2*k+lg (1-t)-lg t+ell)*(a-k*(1-a)+k*v)
      + v*(ell/(1-a)*(a-k*(1-a)+k*v)-2*ell*k) := by
  have e := z.lower r
  have u : 0 ≤ a-k*(1-a)+k*v := add_nonneg z.positive.le (mul_nonneg z.nonneg r)
  have g := z.logarithm
  rw [lg,log_div (z.left.trans_le z.wide).ne' (sub_pos.mpr z.short).ne',sub_div] at g
  change lg b-lg (1-b) ≤ R at g
  have y : 3/2-2*k-R+144269/100000 ≤ 3/2-2*k+lg (1-t)-lg t+ell := by
    linarith only [g,monotone (z.left.trans_le l) h,
      monotone (sub_pos.mpr z.short) (sub_le_sub_left h 1),ell_range.1]
  exact e.trans (add_le_add (mul_le_mul_of_nonneg_right y u)
    (mul_le_mul_of_nonneg_left (sub_le_sub
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ell_range.1
        (sub_nonneg.mpr (z.wide.trans z.short.le))) u)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ell_range.2
        (by norm_num)) z.nonneg)) r))

theorem Slope.line (z : Slope a b L k R) (l : a ≤ t) (h : t ≤ b)
    (p : 0 < x) (xy : x ≤ y) (hi : y ≤ 1) (e : expression x y < diagonal t) :
    x+L*(y-x) < t := by
  by_contra! d
  rw [z.eq,div_mul_eq_mul_div] at d
  have kp := z.nonneg
  have f : 0 < 1+k := by positivity
  have g := (le_div_iff₀ f).mp (sub_le_iff_le_add'.mpr d)
  have y₀ : t ≤ y := by
    apply le_of_mul_le_mul_right _ f
    linarith only [g,xy]
  have w : t-k*(y-t) ≤ x := by linarith only [g]
  have u := add_pos_of_pos_of_nonneg z.positive (mul_nonneg kp (sub_nonneg.mpr hi))
  exact e.not_ge (saturation p (z.left.trans_le l) (h.trans_lt z.short)
    y₀ hi l w kp u (by linarith only [w,l,mul_le_mul_of_nonneg_left l kp])
    (z.budget l h (sub_nonneg.mpr hi)))


end Frankl.AdjacentGap
