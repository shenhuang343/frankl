module

public import Frankl.RatioProfile

/-!
# Two linear estimates for a fixed missing proportion
-/

@[expose] public section
namespace Frankl.FinerFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {h s d : ℝ}

/-- The first estimate uses the total boundary alone. -/
def Basic (h s : ℝ) : Prop :=
  (7/20-h/2)*s ≥ (min h (17/40)+7/40-h)*(1-h)

/-- The second estimate uses also the contribution of the largest direction. -/
def Extra (h s d : ℝ) : Prop :=
  (19/40-h/2)*s+d/8 ≥ (min h (17/40)+7/40-h/2)*(1-h)

lemma Basic.mono (u : h ≤ 1/2) {t : ℝ} (e : Basic h s) (p : s ≤ t) :
    Basic h t := le_trans e (mul_le_mul_of_nonneg_left p (by linarith only [u]))

lemma Extra.of_line (u : h ≤ 1/2) {t : ℝ} (e : Extra h t h) (p : t+(h-d) ≤ s) (m : d ≤ h) :
    Extra h s d := by
  have b : 1/8 ≤ 19/40-h/2 := by linarith only [u]
  unfold Extra at *
  linarith only [e,mul_le_mul_of_nonneg_right b (show 0 ≤ s-t by linarith only [p,m]),p]

theorem low (e : Admissible h s) (l : 17/60 ≤ h) (u : h ≤ 7/20) : Basic h s := by
  have y : h ≤ 1/2 := by linarith only [u]
  have z : min h (17/40) = h := min_eq_left (by linarith only [u])
  rcases le_total h (7/24) with t|t
  · refine Basic.mono y ?_ (e.start l t)
    rw [Basic,z]
    linarith only [mul_nonneg (show 0 ≤ 9-20*h by linarith only [t])
      (show 0 ≤ 25*h-7 by linarith only [l])]
  rcases le_total h (5/16) with v|v
  · refine Basic.mono y ?_ (e.center t (by linarith only [v]))
    rw [Basic,z]
    linarith only [v]
  rcases le_total h (1/3) with w|w
  · refine Basic.mono y ?_ (e.small w)
    rw [Basic,z]
    linarith only [mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr w),v,w]
  refine Basic.mono y ?_ (e.reflect.unit (by linarith only [w]))
  rw [Basic,z]
  linarith only [mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ 1-h by linarith only [u])]

lemma extended (l : 7/20 ≤ h) (u : h ≤ 1/2) :
    min h (17/40) + 7/40 - h ≤ 3*h*(7/20-h/2) := by
  rcases le_total h (17/40) with v|v
  · rw [min_eq_left v]
    linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr v),l,v]
  rw [min_eq_right v]
  linarith only [mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr u),v,u]

lemma strong (l : 7/20 ≤ h) (u : h ≤ 17/40) :
    7/40*(21/20-h) ≤ 2*h*(7/20-h/2) := by
  linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u),l,u]


lemma direction (l : 7/20 ≤ h) (u : h ≤ 1/2) (v : 0 ≤ d)
    (z : 2*h*(1-h) ≤ (d+1/2)*s) (n : ¬ Basic h s) :
    1/6 ≤ d ∧ 11/20 ≤ h+d := by
  have t : 0 < 7/20-h/2 := by linarith only [u]
  have p : 0 < d+1/2 := by linarith only [v]
  have q : 0 < 1-h := by linarith only [u]
  have e : 2*h*(7/20-h/2) < (d+1/2)*(min h (17/40)+7/40-h) := by
    apply lt_of_mul_lt_mul_right _ q.le
    have k := mul_lt_mul_of_pos_left (lt_of_not_ge n) p
    linarith only [k,mul_le_mul_of_nonneg_right z t.le]
  have a : 1/6 ≤ d := by
    by_contra! g
    have b : d+1/2 < 2/3 := by linarith only [g]
    have y : 0 < 3*h*(7/20-h/2) :=
      mul_pos (by linarith only [l]) t
    linarith only [e,mul_le_mul_of_nonneg_left (extended l u) p.le,
      mul_lt_mul_of_pos_right b y]
  refine ⟨a,?_⟩
  rcases le_total h (17/40) with b|b
  · rw [min_eq_left b] at e
    linarith only [strong l b,e]
  linarith only [a,b]

lemma first_right (u : h ≤ 1/2) : Basic h (7/6-h) := by
  unfold Basic
  rcases le_total h (17/40) with b|b
  · rw [min_eq_left b]
    linarith only [sq_nonneg (h-17/40),b]
  rw [min_eq_right b]
  linarith only [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr u),b,u]

lemma first_mid (l : 7/20 ≤ h) (u : h ≤ 1/2) : Basic h (h+5/16) := by
  unfold Basic
  rcases le_total h (17/40) with b|b
  · rw [min_eq_left b]
    linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr b),l,b]
  rw [min_eq_right b]
  linarith only [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr u),b,u]

lemma first_left (l : 7/20 ≤ h) (u : h ≤ 2/5) : Basic h (h+3/10) := by
  rw [Basic,min_eq_left (show h ≤ 17/40 by linarith only [u])]
  linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)]


lemma second_a (u : h ≤ 3/8) : Extra h (5/8) h := by
  rw [Extra,min_eq_left (show h ≤ 17/40 by linarith only [u])]
  linarith only [sq_nonneg (h-3/8),u]

lemma second_b (l : 3/8 ≤ h) (u : h ≤ 17/40) :
    Extra h (7/16+h/2) h := by
  rw [Extra,min_eq_left u]
  linarith only [sq_nonneg (h-3/8),l]

lemma second_c (l : 17/40 ≤ h) (u : h ≤ 9/20) :
    Extra h (3/2-2*h) h := by
  rw [Extra,min_eq_right l]
  linarith only [sq_nonneg (h-9/20),u]

lemma second_d (l : 9/20 ≤ h) (u : h ≤ 1/2) :
    Extra h (13/8-9*h/4) h := by
  rw [Extra,min_eq_right (show 17/40 ≤ h by linarith only [l])]
  linarith only [sq_nonneg (h-1/2),u]

end Frankl.FinerFC
