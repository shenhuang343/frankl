module

public import Frankl.MeanEnvelope

/-!
# An affine estimate in the intermediate density range
-/

@[expose] public section
namespace Frankl.LevelGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {m a b q u : ℝ} {n : ℕ}

lemma log_seven_sixths : lg (7/6) ≤ 9/40 := by
  have h := log_le_log (by positivity) (by norm_num : (7/6:ℝ)^40 ≤ 2^9)
  rw [log_pow,log_pow] at h
  push_cast at h
  exact (div_le_iff₀ ln).mpr (by linarith)

lemma ratio_five (e : 0 ≤ a) (p : 0 < b) (s : a ≤ 5*b) :
    a*(lg (a+b)-lg a) ≤ 25/19*b := by
  have h := shift_ratio e p s (by positivity)
  rw [show 5*b+b = (5*b)*(6/5) by ring,log_prod (by positivity) (by norm_num)] at h
  linarith only [h,mul_le_mul_of_nonneg_left log_six_fifths p.le,p]

lemma ratio_six (e : 0 ≤ a) (p : 0 < b) (s : a ≤ 6*b) :
    a*(lg (a+b)-lg a) ≤ 27/20*b := by
  have h := shift_ratio e p s (by positivity)
  rw [show 6*b+b = (6*b)*(7/6) by ring,log_prod (by positivity) (by norm_num)] at h
  linarith only [h,mul_le_mul_of_nonneg_left log_seven_sixths p.le]

lemma log_affine (p : 0 < m) (s : 8*m ≤ 2^n) (l : 2^n ≤ 32*m) :
    2^n-8*m ≤ 12*m*((n:ℝ)-lg m-3) := by
  have a := log_dyadic 3
  have b := log_dyadic 5
  norm_num at a b
  have h := secant (a:=(32*m-2^n)/24) (b:=(2^n-8*m)/24) p
    (by norm_num) (by norm_num) a.ge b.ge (by linarith only [l])
    (by linarith only [s]) (by ring) (show _ = 2^n by ring)
  rw [log_width _ p] at h
  linarith only [h]

lemma spare_width (p : 0 < m) (s : 8*m ≤ 2^n) (l : 2^n ≤ 32*m) (k : 12*m ≤ q) :
    2^n-8*m ≤ q*((n:ℝ)-lg m-3) := by
  have h := log_affine p s l
  have d : 0 ≤ (n:ℝ)-lg m-3 := by
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 12*m)
    exact (sub_nonneg.mpr s).trans h
  exact h.trans (mul_le_mul_of_nonneg_right k d)

lemma middle_five (p : 0 < b) (e : 0 ≤ a) (s : 8*(a+b) ≤ 2^n)
    (l : 2^n ≤ 32*(a+b)) (f : a ≤ 5*b) (t : -(2*u-(n:ℝ)*b) ≤ 1/100*2^n) :
    (a+b)*lg (a+b)-a*lg a+16/5*b ≤ 2*(u+b) := by
  have h := spare_width (by linarith) s l (by linarith : 12*(a+b) ≤ 100*b)
  linarith only [ratio_five e p f,t,h,p,f]

lemma middle_six (p : 0 < b) (e : 0 ≤ a) (s : 8*(a+b) ≤ 2^n)
    (l : 2^n ≤ 32*(a+b)) (f : a ≤ 6*b) (t : -(2*u-(n:ℝ)*b) ≤ 1/125*2^n) :
    (a+b)*lg (a+b)-a*lg a+16/5*b ≤ 2*(u+b) := by
  have h := spare_width (by linarith) s l (by linarith : 12*(a+b) ≤ 125*b)
  linarith only [ratio_six e p f,t,h,p,f]


end Frankl.LevelGap
