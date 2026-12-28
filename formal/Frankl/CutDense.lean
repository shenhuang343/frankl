module

public import Frankl.CutBudget

/-!
# Four secants with strictly positive margins
-/

@[expose] public section
namespace Frankl.Truncation
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

lemma log_eighteen : (25:ℝ)/6 ≤ lg 18 := by
  have h := log_le_log (by positivity) (by norm_num : (2:ℝ)^25 ≤ 18^6)
  rw [log_pow,log_pow] at h
  push_cast at h
  exact (le_div_iff₀ ln).mpr (by linarith)

lemma dense {n : ℕ} {m w : ℝ} (s : Table (2^n) n m w) (size : 2^n ≤ 32*m) :
    m*lg m+142/47*m < 2*w := by
  have p : 0 < m := by linarith only [size,(show (0:ℝ) < 2^n by positivity)]
  have a : (1:ℝ) ≤ lg 2 := AverageGap.log_end
  have b : (2:ℝ) ≤ lg 4 := by simpa only [show (2:ℝ)^2=4 by norm_num, Nat.cast_ofNat] using (log_dyadic 2).ge
  have c : (3:ℝ) ≤ lg 8 := by simpa only [show (2:ℝ)^3=8 by norm_num, Nat.cast_ofNat] using (log_dyadic 3).ge
  have d := log_eighteen
  have e : (5:ℝ) ≤ lg 32 := by simpa only [show (2:ℝ)^5=32 by norm_num, Nat.cast_ofNat] using (log_dyadic 5).ge
  rcases le_total (2^n) (4*m) with l|l
  · have h := secant (a:=(4*m-2^n)/2) (b:=(2^n-2*m)/2) p
      (by norm_num) (by norm_num) a b (by linarith only [l])
      (by linarith only [s.card,p]) (by ring) (show _ = 2^n by ring)
    rw [log_width _ p] at h
    linarith only [s.three,h,l,p,s.card]
  rcases le_total (2^n) (8*m) with k|k
  · have h := secant (a:=(8*m-2^n)/4) (b:=(2^n-4*m)/4) p
      (by norm_num) (by norm_num) b c (by linarith only [k])
      (by linarith only [l]) (by ring) (show _ = 2^n by ring)
    rw [log_width _ p] at h
    linarith only [s.two,h,l,k,p]
  rcases le_total (2^n) (18*m) with g|g
  · have h := secant (a:=(18*m-2^n)/10) (b:=(2^n-8*m)/10) p
      (by norm_num) (by norm_num) c d (by linarith only [g])
      (by linarith only [k]) (by ring) (show _ = 2^n by ring)
    rw [log_width _ p] at h
    linarith only [s.one,h,k,g,p]
  have h := secant (a:=(32*m-2^n)/14) (b:=(2^n-18*m)/14) p
    (by norm_num) (by norm_num) d e (by linarith only [size])
    (by linarith only [g]) (by ring) (show _ = 2^n by ring)
  rw [log_width _ p] at h
  linarith only [s.zero,h,g,size,p]

end Frankl.Truncation
