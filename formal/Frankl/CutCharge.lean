module

public import Frankl.RealExpansion

/-!
# Split costs at the five twenty-sixths cutoff
-/

@[expose] public section
namespace Frankl.Truncation
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {N h b o T a q : ℝ}

lemma log_six_fifths : lg (6/5) ≤ 116/441 := by
  have h : (6/5:ℝ)^441 ≤ 2^116 := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    exact_mod_cast (show (6:ℕ)^441 ≤ 2^116*5^441 by decide +kernel)
  have g := log_le_log (by positivity) h
  rw [log_pow,log_pow] at g
  push_cast at g
  exact (div_le_iff₀ ln).mpr (by linarith)

lemma fifth_charge (ha : 0 ≤ a) (hb : 0 < b) (hq : a ≤ q) (size : 5*b ≤ q) :
    (a+b)*lg (a+b)-a*lg a ≤ b*lg q+232/147*b := by
  have h := chord_bound (x:=q) (y:=q*(6/5)) (by linarith) (by linarith)
    (s:=q-5*b) (t:=5*b) (by linarith) (by linarith) (by linarith)
    (m:=q+b) (by ring)
  have p : 0 < q := by linarith
  rw [log_prod p (by norm_num)] at h
  apply (shift ha hb hq).trans
  apply le_of_mul_le_mul_left _ p
  linarith only [h,mul_le_mul_of_nonneg_left log_six_fifths (mul_pos hb p).le]

lemma scale_charge (p : 0 < b) (s : 3*b ≤ q) :
    (q+8*b/21)*(lg (q+b)-lg q) ≤ 29/20*b := by
  have v : 0 < q := by linarith
  have d : 0 ≤ lg (q+b)-lg q := sub_nonneg.mpr
    (div_le_div_of_nonneg_right (log_le_log v (by linarith)) ln.le)
  have e : q+8*b/21 ≤ 501/500*(q+3*b/8) := by linarith only [p,s]
  linarith only [mul_le_mul_of_nonneg_right e d,scaled p s,p]

lemma cutoff_charge (a0 : 0 ≤ a) (p : 0 < b) (s : a ≤ q) (v : 3*b ≤ q) :
    (a+b)*lg (a+b)-a*lg a ≤
      b*(8/21*lg q+13/21*lg (a+b)+29/20) := by
  have x := shift a0 p s
  have y := shift_ratio a0 p s (by linarith)
  have z := scale_charge p v
  linarith only [x,y,z]

lemma sparse_width (n : ℕ) (m : ℝ) (h : 0 < m) (s : 32*m ≤ 2^n*2) :
    lg m+4 ≤ n := by
  have l : (32:ℝ) ≤ 2^(n+1)/m := (le_div_iff₀ h).mpr (by rwa [pow_succ])
  have u : lg 32 ≤ lg (2^(n+1)/m) :=
    div_le_div_of_nonneg_right (log_le_log (by norm_num) l) ln.le
  rw [log_width _ h,Nat.cast_add,Nat.cast_one] at u
  have t := log_dyadic 5
  norm_num at t
  linarith only [t,u]

lemma cutoff_rate (f : Facts N h b o T) (large : 5*N ≤ 26*h) : -(8/21)*o ≤ T := by
  have g := (f.rates (by linarith only [large,f.h0])).1
  apply le_of_mul_le_mul_left _ (show 0 < N-h by linarith only [f.pos,f.small])
  linarith only [g,mul_le_mul_of_nonneg_right large f.o0]

end Frankl.Truncation
