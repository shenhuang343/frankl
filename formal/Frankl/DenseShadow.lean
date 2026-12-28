module

public import Frankl.ShadowScores

/-!
# Three secants in reciprocal density
-/

@[expose] public section
namespace Frankl.MinimumShadow
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

lemma log_three : (19:ℝ)/12 ≤ lg 3 := by
  have h := log_le_log (by positivity) (by norm_num : (2:ℝ)^19 ≤ 3^12)
  rw [log_pow,log_pow] at h
  push_cast at h
  exact (le_div_iff₀ ln).mpr (by linarith)

lemma log_ten : (33:ℝ)/10 ≤ lg 10 := by
  have h := log_le_log (by positivity) (by norm_num : (2:ℝ)^33 ≤ 10^10)
  rw [log_pow,log_pow] at h
  push_cast at h
  exact (le_div_iff₀ ln).mpr (by linarith)

lemma log_switch : (113:ℝ)/29 ≤ lg (149/10) := by
  have h := log_le_log (by positivity) (by norm_num : (2:ℝ)^113 ≤ (149/10)^29)
  rw [log_pow,log_pow] at h
  push_cast at h
  exact (le_div_iff₀ ln).mpr (by linarith)

lemma log_twentyfive : (65:ℝ)/14 ≤ lg 25 := by
  have h := log_le_log (by positivity) (by norm_num : (2:ℝ)^65 ≤ 25^14)
  rw [log_pow,log_pow] at h
  push_cast at h
  exact (le_div_iff₀ ln).mpr (by linarith)

lemma dense {n : ℕ} {m w : ℝ} (s : Scores (2^n) n m w)
    (size : 2^n ≤ 25*m) : m*lg m+14/5*m ≤ 2*w := by
  have p : 0 < m := by linarith only [size,(show (0:ℝ) < 2^n by positivity)]
  rcases le_total (2^n) (10*m) with l|l
  · have h := secant (a:=(10*m-2^n)/7) (b:=(2^n-3*m)/7) p
      (by norm_num) (by norm_num) log_three log_ten (by linarith only [l])
      (by linarith only [s.card]) (by ring) (show _ = 2^n by ring)
    rw [log_width _ p] at h
    linarith only [s.two,h,l]
  rcases le_total (10*2^n) (149*m) with k|k
  · have h := secant (a:=(149*m-10*2^n)/49) (b:=(10*2^n-100*m)/49) p
      (by norm_num) (by norm_num) log_ten log_switch (by linarith only [k])
      (by linarith only [l]) (by ring) (show _ = 2^n by ring)
    rw [log_width _ p] at h
    linarith only [s.one,h,k,p]
  have h := secant (a:=(250*m-10*2^n)/101) (b:=(10*2^n-149*m)/101) p
    (by norm_num) (by norm_num) log_switch log_twentyfive (by linarith only [size])
    (by linarith only [k]) (by ring) (show _ = 2^n by ring)
  rw [log_width _ p] at h
  linarith only [s.zero,h,k,size]

end Frankl.MinimumShadow
