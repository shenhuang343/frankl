module

public import Frankl.LayerPrice

/-!
# Interpolation with the three-generator class treated separately
-/

@[expose] public section
namespace Frankl.LevelGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {a b t e x y L z β γ p q : ℝ}

def Piecewise (t : ℝ) := Regular t ∨ t = 1/3

lemma linear_cap (r : Piecewise t) {k : ℕ} (h : 2 ≤ k) (l : 0 ≤ p) (v : p ≤ 1) :
    min 1 (t*((1+p)*2^k)) = (1-p)*min 1 (t*2^k)+p*min 1 (t*2^(k+1)) := by
  have g : t*2^k ≤ 1/2 ∨ 1 ≤ t*2^k := by
    rcases r with r|r
    · rcases r.2.2 k with u|u|u
      · exact .inl u
      · exact .inr u.ge
      exact .inr (by linarith)
    right
    rw [r]
    linarith only [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h]
  have d : 0 ≤ t := r.elim (fun x => x.1) (by intro f;rw [f];norm_num)
  have pos : 0 ≤ t*2^k := mul_nonneg d (by positivity)
  have left : t*2^k ≤ t*((1+p)*2^k) := by linarith only [mul_nonneg l pos]
  have right : t*((1+p)*2^k) ≤ t*2^(k+1) := by
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right v pos]
  rcases g with f|f
  · have m : t*2^(k+1) ≤ 1 := by rw [pow_succ];linarith only [f]
    rw [min_eq_right (right.trans m),min_eq_right (left.trans (right.trans m)),
      min_eq_right m,pow_succ]
    ring
  rw [min_eq_left (f.trans left),min_eq_left f,min_eq_left (f.trans (left.trans right))]
  ring

lemma constant_cap (r : Piecewise t) (h : 128 ≤ x) :
    min 1 (t*x) = min 1 (t*128) := by
  have g : t=0 ∨ 2 ≤ 128*t := r.elim (fun f => f.2.1) (by intro f;rw [f];norm_num)
  rcases g with f|f
  · simp [f]
  have u : 1 ≤ t*128 := by linarith
  rw [min_eq_left (u.trans (mul_le_mul_of_nonneg_left h (by linarith))),
    min_eq_left u]

lemma as_bill (L z γ β t e a b x y : ℝ) :
    fee L z γ β t e a b x y = Truncation.bill L γ t x y +
      (1-β)*min 1 (t*x)+min 1 (e*x)+
       2*(min 1 (b*x)-min 1 (a*x))-z/2*(b-a)*x := by
  unfold fee Truncation.bill
  ring

structure Pieces (t e a b : ℝ) : Prop where
  tr : Regular t
  er : Piecewise e
  ar : Piecewise a
  br : Piecewise b

lemma between (s : Pieces t e a b) {k : ℕ} (h : 2 ≤ k) (l : 0 ≤ p) (v : p ≤ 1)
    (g : 0 ≤ γ) :
    fee L z γ β t e a b ((1+p)*2^k) (k+p) ≤
      (1-p)*fee L z γ β t e a b (2^k) k +
      p*fee L z γ β t e a b (2^(k+1)) (k+1) := by
  rw [as_bill,as_bill,as_bill,linear_cap (.inl s.tr) h l v,linear_cap s.er h l v,
    linear_cap s.br h l v,linear_cap s.ar h l v]
  have d := Truncation.chord (L:=L) s.tr g l v k
  rw [pow_succ] at d ⊢
  linarith only [d]

lemma after (s : Pieces t e a b) (h : 128 ≤ x) (g : 0 ≤ γ) (q : 0 ≤ z) (v : a ≤ b) :
    fee L z γ β t e a b x (6+x/128) ≤ fee L z γ β t e a b 128 7+(x-128)/128 := by
  rw [as_bill,as_bill,constant_cap (.inl s.tr) h,constant_cap s.er h,constant_cap s.br h,
    constant_cap s.ar h]
  have d := mul_nonneg (mul_nonneg q (sub_nonneg.mpr v)) (sub_nonneg.mpr h)
  linarith only [d,Truncation.tail (L:=L) s.tr g h]


end Frankl.LevelGap
