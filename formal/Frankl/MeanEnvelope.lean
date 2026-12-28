module

public import Frankl.LevelTable

/-!
# A gap of eight fifths on the denser and smaller families
-/

@[expose] public section
namespace Frankl.LevelGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def need (m : ℝ) := m*lg m+16/5*m

lemma five_bounds : (23:ℝ)/10 ≤ lg 5 ∧ lg 5 ≤ 7/3 := by
  have g := log_le_log (by positivity) (by norm_num : (2:ℝ)^23 ≤ 5^10)
  have h := log_le_log (by positivity) (by norm_num : (5:ℝ)^3 ≤ 2^7)
  rw [log_pow,log_pow] at g h
  push_cast at g h
  exact ⟨(le_div_iff₀ ln).mpr (by linarith),(div_le_iff₀ ln).mpr (by linarith)⟩

lemma upper_knot : (33:ℝ)/10 ≤ lg (197/20) := by
  have h := log_le_log (by positivity) (by norm_num : (2:ℝ)^33 ≤ (197/20)^10)
  rw [log_pow,log_pow] at h
  push_cast at h
  exact (le_div_iff₀ ln).mpr (by linarith)

lemma log_four : lg 16 = 4 := by
  have h := log_dyadic 4
  norm_num at h
  exact h

theorem dense {n : ℕ} {m w : ℝ} (s : Envelope (2^n) n m w) (size : 2^n ≤ 16*m) :
    need m < 2*w := by
  unfold need
  have p : 0 < m := by linarith only [size,(show (0:ℝ) < 2^n by positivity)]
  rcases le_total (2^n) (5*m) with l|l
  · have h := secant (a:=(5*m-2^n)/2) (b:=(2^n-3*m)/2) p
      (by norm_num) (by norm_num) precise.1 five_bounds.1 (by linarith only [l])
      (by linarith only [s.card]) (by ring) (show _ = 2^n by ring)
    rw [log_width _ p] at h
    linarith only [s.three,h,l,p,s.card]
  rcases le_total (2^n) (197/20*m) with k|k
  · have h := secant (a:=(197*m-20*2^n)/97) (b:=(20*2^n-100*m)/97) p
      (by norm_num) (by norm_num) five_bounds.1 upper_knot (by linarith only [k])
      (by linarith only [l]) (by ring) (show _ = 2^n by ring)
    rw [log_width _ p] at h
    linarith only [s.two,h,l,k,p]
  have h := secant (a:=(320*m-20*2^n)/123) (b:=(20*2^n-197*m)/123) p
    (by norm_num) (by norm_num) upper_knot log_four.ge (by linarith only [size])
    (by linarith only [k]) (by ring) (show _ = 2^n by ring)
  rw [log_width _ p] at h
  linarith only [s.one,h,k,size,p]

lemma short_chord {m w : ℝ} (h : 5 ≤ m) (l : m ≤ 16) (v : 8*m ≤ 2*w+12) :
    need m ≤ 2*w := by
  have y := chord_bound (x:=5) (y:=16) (by norm_num) (by norm_num)
    (s:=16-m) (t:=m-5) (by linarith) (by linarith) (by linarith) (m:=m) (by ring)
  rw [log_four] at y
  have z := mul_le_mul_of_nonneg_left five_bounds.2 (sub_nonneg.mpr l)
  unfold need
  linarith only [y,z,h,l,v]

theorem low_dimension {n m w : ℕ} (c : Discrete n m w) (s : n ≤ 6) (p : 5 ≤ m) :
    need m ≤ 2*w := by
  have ⟨a,b,d⟩ := short_table c s
  rcases le_total m 16 with v|v
  · exact short_chord (by exact_mod_cast p) (by exact_mod_cast v) (by exact_mod_cast b)
  have h : (m:ℝ) ≤ 19 := by exact_mod_cast a
  have k : 9*(m:ℝ) ≤ 2*w+24 := by exact_mod_cast d
  have g := power_chord (k:=4) (b:=m) (by norm_num;exact v) (by norm_num;linarith)
  norm_num at g
  unfold need
  linarith only [k,h,g]


end Frankl.LevelGap
