module

public import Frankl.QuarterInduct

/-!
# Strict dense bound up to reciprocal density eight
-/

@[expose] public section
namespace Frankl.QuarterMean
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma seven_halves : 9/5 ≤ lg (7/2) := by
  have h := log_le_log (by positivity) (by norm_num : (2:ℝ)^9 ≤ (7/2)^5)
  rw [log_pow,log_pow] at h
  push_cast at h
  exact (le_div_iff₀ ln).mpr (by linarith only [h])

lemma near_five : 229/100 ≤ lg (49/10) := by
  have h := log_le_log (by positivity) (by norm_num : (2:ℝ)^229 ≤ (49/10)^100)
  rw [log_pow,log_pow] at h
  push_cast at h
  exact (le_div_iff₀ ln).mpr (by linarith only [h])

lemma lower_six : 31/12 ≤ lg (6) := by
  have h := log_le_log (by positivity) (by norm_num : (2:ℝ)^31 ≤ (6)^12)
  rw [log_pow,log_pow] at h
  push_cast at h
  exact (le_div_iff₀ ln).mpr (by linarith only [h])

lemma near_eight : 197/68 ≤ lg (149/20) := by
  have h := log_le_log (by positivity) (by norm_num : (2:ℝ)^197 ≤ (149/20)^68)
  rw [log_pow,log_pow] at h
  push_cast at h
  exact (le_div_iff₀ ln).mpr (by linarith only [h])

lemma lower_eight : 3/1 ≤ lg (8) := by
  have h := log_le_log (by positivity) (by norm_num : (2:ℝ)^3 ≤ (8)^1)
  rw [log_pow,log_pow] at h
  push_cast at h
  exact (le_div_iff₀ ln).mpr (by linarith only [h])

variable {n : ℕ} {m w x l t u v d q : ℝ}

lemma strict_line (pos : 0 < m) (left : 0 < l) (between : l < t)
    (low : l*m ≤ 2^n) (high : 2^n ≤ t*m) (endp : 2^n < 8*m)
    (lg₁ : u ≤ lg l) (lg₂ : v ≤ lg t)
    (first : (d-1/100000)*l ≤ u+(q-7/2-8/100000))
    (last : (d-1/100000)*t ≤ v+(q-7/2-8/100000))
    (price : (n:ℝ)*m-2*w+q*m ≤ d*2^n) : m*lg m+7/2*m < 2*w := by
  have h := line_secant pos left between low high lg₁ lg₂ first last
  linarith only [h,endp,price]

lemma dense_cost (r : Dense n m ((n:ℝ)*m-2*w) x)
    (p : 7 ≤ n) (lo : 3*m ≤ 2^n) (hi : 2^n < 8*m) :
    m*lg m+7/2*m < 2*w := by
  have e : 0 < m := by linarith only [hi,show (0:ℝ) < 2^n by positivity]
  rcases le_total (2^n) (7/2*m) with a|a
  · exact strict_line e (by norm_num) (by norm_num) lo a hi precise.1 seven_halves
      (by norm_num) (by norm_num) r.hist.high
  rcases le_total (2^n) (49/10*m) with b|b
  · exact strict_line e (by norm_num) (by norm_num) a b hi seven_halves near_five
      (by norm_num) (by norm_num) r.hist.three
  rcases le_total (2^n) (6*m) with c|c
  · exact strict_line e (by norm_num) (by norm_num) b c hi near_five lower_six
      (by norm_num) (by norm_num) (r.half p)
  rcases le_total (2^n) (149/20*m) with f|f
  · exact strict_line e (by norm_num) (by norm_num) c f hi lower_six near_eight
      (by norm_num) (by norm_num) (r.quarter p)
  exact strict_line e (by norm_num) (by norm_num) f hi.le hi near_eight lower_eight
    (by norm_num) (by norm_num) (r.two p)

theorem large_dense (rule : Rule α) (cl : Joined P) (r : Reduces P)
    (V : Finset α) (s : 7 ≤ #V)
    (hi : 2^#V < 8*(#(P ∩ V.powerset):ℝ)) :
    (#(P ∩ V.powerset):ℝ)*lg #(P ∩ V.powerset)+7/2*#(P ∩ V.powerset) <
      2*AverageGap.mass (P ∩ V.powerset) :=
  dense_cost (dense rule cl r V (by omega)) s (table (discrete cl r V) s).card hi

end Frankl.QuarterMean
