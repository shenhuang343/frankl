module

public import Frankl.AsymmetricGap
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Four secants on the interval from one half to two
-/

@[expose] public section
namespace Frankl.AverageGap
open Finset LocalWeights Real CommonBinary

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma log_mid : (7:ℝ)/12 ≤ lg (3/2) := by
  have h := log_le_log (by positivity) (by norm_num : (2:ℝ)^19 ≤ 3^12)
  rw [log_pow,log_pow] at h
  push_cast at h
  unfold lg
  apply (le_div_iff₀ ln).mpr
  rw [log_div (by norm_num) (by norm_num)]
  linarith

lemma log_low : -(5:ℝ)/12 ≤ lg (3/4) := by
  have h := log_mid
  unfold lg at *
  rw [show (3:ℝ)/4 = 3/2/2 by norm_num, log_div (by norm_num) (by norm_num),
    sub_div,div_self ln.ne']
  linarith

lemma log_start : (-1:ℝ) ≤ lg (1/2) := by
  unfold lg
  rw [one_div,log_inv,neg_div,div_self ln.ne']

lemma log_end : (1:ℝ) ≤ lg 2 := by
  unfold lg
  rw [div_self ln.ne']

lemma log_one' : (0:ℝ) ≤ lg 1 := by simp [lg]

lemma secant {x y a b u v m N : ℝ} (p : 0 < m) (l : 0 < x) (r : 0 < y)
    (hx : u ≤ lg x) (hy : v ≤ lg y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (w : a+b=m) (e : a*x+b*y=N) :
    a*u + b*v ≤ m*lg (N/m) := by
  have d : a/m+b/m=1 := by rw [← add_div,w,div_self p.ne']
  have z := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr l) (Set.mem_Ioi.mpr r)
    (div_nonneg ha p.le) (div_nonneg hb p.le) d
  simp only [smul_eq_mul] at z
  rw [show a/m*x+b/m*y=N/m by rw [← e]; ring] at z
  have q : a * log x + b * log y ≤ m * log (N/m) := by
    have t := mul_le_mul_of_nonneg_left z p.le
    rwa [mul_add,← mul_assoc,← mul_assoc m (b/m),
      mul_div_cancel₀ _ p.ne',mul_div_cancel₀ _ p.ne'] at t
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb))
  unfold lg
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right q ln.le

theorem line_bound {m N b c G : ℝ} (p : 0 < m) (u : 0 ≤ b) (v : 0 ≤ c)
    (e : N+b=m+c) (first : m-N ≤ G) (second : 2*(m-N) ≤ G)
    (base : 0 ≤ G + m*lg (N/m)) (third : m ≤ 2*N → m-N+N/3-c ≤ G) :
    m/5 ≤ (7:ℝ)/30*(2*b+c) + G + m*lg (N/m) := by
  by_cases l : m ≤ 2*N
  · have h := third l
    by_cases f : 4*N ≤ 3*m
    · have t := secant (a:=3*m-4*N) (b:=4*N-2*m) p (by norm_num) (by norm_num)
        log_start log_low (by linarith) (by linarith) (by ring) (show _ = N by ring)
      linarith
    by_cases g : N ≤ m
    · have t := secant (a:=4*m-4*N) (b:=4*N-3*m) p (by norm_num) (by norm_num)
        log_low log_one' (by linarith) (by linarith) (by ring) (show _ = N by ring)
      linarith
    by_cases k : 2*N ≤ 3*m
    · have t := secant (a:=3*m-2*N) (b:=2*N-2*m) p (by norm_num) (by norm_num)
        log_one' log_mid (by linarith) (by linarith) (by ring) (show _ = N by ring)
      linarith
    by_cases j : N ≤ 2*m
    · have t := secant (a:=4*m-2*N) (b:=2*N-3*m) p (by norm_num) (by norm_num)
        log_mid log_end (by linarith) (by linarith) (by ring) (show _ = N by ring)
      linarith
    linarith
  linarith

end Frankl.AverageGap
