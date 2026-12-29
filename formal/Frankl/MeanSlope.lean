module

public import Frankl.MeanKnots

/-!
# A bound for each added row over a range of densities
-/

@[expose] public section
namespace Frankl.SharpMean
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {n : ℕ} {l t m u v a b c w d k z q r : ℝ}

lemma ratio_bound (e : 0 ≤ a) (p : 0 < b) (positive : 0 < c)
    (bound : a ≤ c*b) (h : lg (1+1/c) ≤ k) :
    a*(lg (a+b)-lg a) ≤ c*k*b := by
  have g := shift_ratio e p bound (by positivity)
  rw [show c*b+b=c*b*(1+1/c) by field_simp,
    log_prod (by positivity) (by positivity)] at g
  linarith only [g,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ c*b)]

lemma line_secant (pos : 0 < m) (left : 0 < l) (between : l < t)
    (low : l*m ≤ 2^n) (high : 2^n ≤ t*m)
    (lg₁ : u ≤ lg l) (lg₂ : v ≤ lg t) (first : d*l ≤ u+q) (last : d*t ≤ v+q) :
    d*2^n ≤ m*((n:ℝ)-lg m+q) := by
  let x := (t*m-2^n)/(t-l)
  let y := (2^n-l*m)/(t-l)
  have p := sub_pos.mpr between
  have x0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr high) p.le
  have y0 : 0 ≤ y := div_nonneg (sub_nonneg.mpr low) p.le
  have s : x+y=m := by unfold x y;field_simp;ring
  have e : x*l+y*t=2^n := by unfold x y;field_simp;ring
  have h := secant pos left (left.trans between) lg₁ lg₂ x0 y0 s e
  rw [log_width _ pos] at h
  linarith only [h,congrArg (fun z => d*z) e,congrArg (fun z => z*q) s,
    mul_le_mul_of_nonneg_left first x0,mul_le_mul_of_nonneg_left last y0]

lemma added (e : 0 ≤ a) (p : 0 < b) (positive : 0 < c) (d0 : 0 ≤ d)
    (bound : a ≤ c*b) (h : lg (1+1/c) ≤ k)
    (score : z*b-(2*w-(n:ℝ)*b) ≤ d*2^n)
    (left : 0 < l) (between : l < t) (low : l*(a+b) ≤ 2^n) (high : 2^n ≤ t*(a+b))
    (lg₁ : u ≤ lg l) (lg₂ : v ≤ lg t)
    (first : d*(c+1)*l ≤ u+(2+z-r-c*k)) (last : d*(c+1)*t ≤ v+(2+z-r-c*k)) :
    (a+b)*lg (a+b)-a*lg a+r*b ≤ 2*(w+b) := by
  have pos : 0 < a+b := by positivity
  have y := line_secant pos left between low high lg₁ lg₂ first last
  have g : d*2^n ≤ b*((n:ℝ)-lg (a+b)+(2+z-r-c*k)) := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [mul_le_mul_of_nonneg_right y p.le,
      mul_le_mul_of_nonneg_right (show a+b ≤ (c+1)*b by linarith only [bound])
        (by positivity : 0 ≤ d*2^n)]
  linarith only [score,g,ratio_bound e p positive bound h]

lemma log_first : 100/57 ≤ lg (27/8) := by
  have h := log_prod (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<27/8)
  have t := log_dyadic 1
  norm_num at t h
  linarith only [t,h,log_end]

lemma log_last : 5 ≤ lg 32 := by
  have t := log_dyadic 5
  norm_num at t
  exact t.ge

lemma six_interval (e : 0 ≤ a) (p : 0 < b) (bound : a ≤ 6*b)
    (s : 27/8*(a+b) ≤ 2^n) (v : 2^n ≤ 16*(a+b))
    (score : 3/2*b-(2*w-(n:ℝ)*b) ≤ 21/1000*2^n) :
    (a+b)*lg (a+b)-a*lg a+171/50*b ≤ 2*(w+b) :=
  added e p (by norm_num) (by norm_num) bound (by norm_num;exact log_six) score
    (by norm_num) (by norm_num) s v log_first log_four.ge (by norm_num) (by norm_num)


lemma five_interval (e : 0 ≤ a) (p : 0 < b) (bound : a ≤ 5*b)
    (s : 27/8*(a+b) ≤ 2^n) (v : 2^n ≤ 16*(a+b))
    (score : 3/2*b-(2*w-(n:ℝ)*b) ≤ 51/2000*2^n) :
    (a+b)*lg (a+b)-a*lg a+171/50*b ≤ 2*(w+b) :=
  added e p (by norm_num) (by norm_num) bound (by norm_num;exact log_six_fifths) score
    (by norm_num) (by norm_num) s v log_first log_four.ge (by norm_num) (by norm_num)

lemma nine_interval (e : 0 ≤ a) (p : 0 < b) (bound : a ≤ 9/2*b)
    (s : 27/8*(a+b) ≤ 2^n) (v : 2^n ≤ 16*(a+b))
    (score : 3/2*b-(2*w-(n:ℝ)*b) ≤ 57/2000*2^n) :
    (a+b)*lg (a+b)-a*lg a+171/50*b ≤ 2*(w+b) :=
  added e p (by norm_num) (by norm_num) bound (by norm_num;exact log_nine) score
    (by norm_num) (by norm_num) s v log_first log_four.ge (by norm_num) (by norm_num)

lemma seventeen_interval (e : 0 ≤ a) (p : 0 < b) (bound : a ≤ 17/4*b)
    (s : 27/8*(a+b) ≤ 2^n) (v : 2^n ≤ 16*(a+b))
    (score : 3/2*b-(2*w-(n:ℝ)*b) ≤ 3/100*2^n) :
    (a+b)*lg (a+b)-a*lg a+171/50*b ≤ 2*(w+b) :=
  added e p (by norm_num) (by norm_num) bound (by norm_num;exact log_seventeen) score
    (by norm_num) (by norm_num) s v log_first log_four.ge (by norm_num) (by norm_num)

lemma log_third_cost : lg (4/3) ≤ 5/12 := by
  have h := log_width 2 (m:=3) (by norm_num)
  norm_num at h
  linarith only [h,precise.1]

lemma exceptional_interval (e : 0 ≤ a) (p : 0 < b) (bound : a ≤ 3*b)
    (s : 27/8*(a+b) ≤ 2^n) (v : 2^n ≤ 16*(a+b))
    (score : 3/2*b-(2*w-(n:ℝ)*b) ≤ 3/100*2^n) :
    (a+b)*lg (a+b)-a*lg a+343/100*b ≤ 2*(w+b) :=
  added e p (by norm_num) (by norm_num) bound (by norm_num;exact log_third_cost) score
    (by norm_num) (by norm_num) s v log_first log_four.ge (by norm_num) (by norm_num)

lemma zero_interval (e : 0 ≤ a) (p : 0 < b) (bound : a ≤ 6*b)
    (s : 16*(a+b) ≤ 2^n) (v : 2^n ≤ 32*(a+b))
    (score : -(2*w-(n:ℝ)*b) ≤ 1/100*2^n) :
    (a+b)*lg (a+b)-a*lg a+171/50*b ≤ 2*(w+b) :=
  added e p (by norm_num) (by norm_num) bound (by norm_num;exact log_six)
    (z:=0) (d:=1/100) (by simpa using score)
    (by norm_num) (by norm_num) s v log_four.ge log_last (by norm_num) (by norm_num)

lemma zero_exceptional (e : 0 ≤ a) (p : 0 < b) (bound : a ≤ 3*b)
    (s : 16*(a+b) ≤ 2^n) (v : 2^n ≤ 32*(a+b))
    (score : -(2*w-(n:ℝ)*b) ≤ 1/100*2^n) :
    (a+b)*lg (a+b)-a*lg a+343/100*b ≤ 2*(w+b) :=
  added e p (by norm_num) (by norm_num) bound (by norm_num;exact log_third_cost)
    (z:=0) (d:=1/100) (by simpa using score)
    (by norm_num) (by norm_num) s v log_four.ge log_last (by norm_num) (by norm_num)

end Frankl.SharpMean
