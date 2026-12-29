module

public import Frankl.MeanFaces

/-!
# Rational secants and the dense interval up to 27/4
-/

@[expose] public section
namespace Frankl.SharpMean
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma log_middle : 41/20 ≤ lg (83/20) := by
  have h := log_le_log (by positivity) (by norm_num : (2:ℝ)^41 ≤ (83/20)^20)
  rw [log_pow,log_pow] at h
  push_cast at h
  exact (le_div_iff₀ ln).mpr (by linarith only [h])

lemma log_end : 157/57 ≤ lg (27/4) := by
  have h := log_le_log (by positivity) (by norm_num : (2:ℝ)^157 ≤ (27/4)^57)
  rw [log_pow,log_pow] at h
  push_cast at h
  exact (le_div_iff₀ ln).mpr (by linarith only [h])

lemma line_mass {n : ℕ} {m w : ℝ} (f : Lines n m w)
    (lo : 3*m ≤ 2^n) (hi : 2^n ≤ 27/4*m) :
    m*lg m+171/50*m ≤ 2*w := by
  have p : 0 < m := by linarith only [hi,show (0:ℝ)<2^n by positivity]
  rcases le_total (2^n) (83/20*m) with e|e
  · have h := secant (a:=(83*m-20*2^n)/23) (b:=(20*2^n-60*m)/23) p
      (by norm_num) (by norm_num) precise.1 log_middle (by linarith only [e])
      (by linarith only [lo]) (by ring) (show _ = 2^n by ring)
    rw [log_width _ p] at h
    linarith only [lo,e,f.up,h,p]
  have h := secant (a:=(135*m-20*2^n)/52) (b:=(20*2^n-83*m)/52) p
    (by norm_num) (by norm_num) log_middle log_end (by linarith only [hi])
    (by linarith only [e]) (by ring) (show _ = 2^n by ring)
  rw [log_width _ p] at h
  linarith only [e,hi,f.low,h,p]

theorem dense_mass (rule : FaceRule α) (cl : Joined P) (r : Reduces P)
    (V : Finset α) (s : 6 ≤ #V)
    (hi : 2^#V ≤ 27/4*(#(P ∩ V.powerset):ℝ)) :
    bill #(P ∩ V.powerset) ≤ 2*AverageGap.mass (P ∩ V.powerset) := by
  have c := discrete cl r V
  have t : 3*(#(P ∩ V.powerset):ℝ) ≤ 2^#V := by
    rcases s.eq_or_lt with u|u
    · have q := c.count
      rw [← u] at q ⊢
      have v : #(P ∩ V.powerset) ≤ 19 := q
      norm_num
      exact_mod_cast (show 3*#(P ∩ V.powerset) ≤ 64 by omega)
    exact (table c u).card
  refine le_trans ?_ (line_mass (lines rule cl r V s) t hi)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold rate
  split
  · linarith only [precise.1]
  exact le_rfl

lemma log_six : lg (7/6) ≤ 51/229 := by
  have h := log_le_log (by positivity) (by norm_num : (7/6:ℝ)^229 ≤ 2^51)
  rw [log_pow,log_pow] at h
  push_cast at h
  exact (div_le_iff₀ ln).mpr (by linarith only [h])

lemma log_nine : lg (11/9) ≤ 20/69 := by
  have h := log_le_log (by positivity) (by norm_num : (11/9:ℝ)^69 ≤ 2^20)
  rw [log_pow,log_pow] at h
  push_cast at h
  exact (div_le_iff₀ ln).mpr (by linarith only [h])

lemma log_seventeen : lg (21/17) ≤ 18/59 := by
  have h := log_le_log (by positivity) (by norm_num : (21/17:ℝ)^59 ≤ 2^18)
  rw [log_pow,log_pow] at h
  push_cast at h
  exact (div_le_iff₀ ln).mpr (by linarith only [h])

end Frankl.SharpMean
