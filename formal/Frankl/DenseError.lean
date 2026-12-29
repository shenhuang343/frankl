module

public import Frankl.DenseExample

/-!
# An explicit error of at most t divided by two to the t
-/

@[expose] public section
namespace Frankl.DenseLimit
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean Avoidance

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {t H m T w : ℝ}

lemma log_ratio (p : 0 < m) (v : m ≤ T) : (lg T-lg m)*m ≤ 2*(T-m) := by
  have d : 0 < T := p.trans_le v
  have g := log_le_sub_one_of_pos (div_pos d p)
  rw [log_div d.ne' p.ne',le_sub_iff_add_le,le_div_iff₀ p] at g
  unfold lg
  rw [← sub_div,div_mul_eq_mul_div,div_le_iff₀ ln]
  linarith only [g,mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ log 2 by
    linarith [log_two_gt_d9]) (sub_nonneg.mpr v)]

lemma window (h : 16 ≤ H) (c : 3*m+10*H=15*H^2+1) :
    4*H^2 ≤ m ∧ m < 5*H^2 ∧ 16*H^2 ≤ 37/10*m := by
  have b : 16*H ≤ H^2 := by nlinarith
  constructor
  · linarith only [b,c,h]
  constructor <;> linarith only [h,b,c]

lemma weighted (a : 4 ≤ t) (b : 16 ≤ H) (c : 3*m+10*H=15*H^2+1)
    (v : 3*T+10*H+2*t=28*H^2+8*t*H) :
    T-28/15*m+2*(5*H^2-m) < 6*t*H := by
  linarith only [a,b,c,v,mul_le_mul_of_nonneg_right a (by linarith : 0 ≤ H)]

lemma error (a : 4 ≤ t) (b : 16 ≤ H) (c : 3*m+10*H=15*H^2+1)
    (v : 3*(2*w-(2*t+4)*m)+10*H+2*t=28*H^2+8*t*H)
    (l : 2*t+4 = lg (16/5)+lg (5*H^2)) :
    w/m-lg m/2 < target/2+t/H := by
  obtain ⟨k,d,_⟩ := window b c
  have z : 0 < H := by linarith only [b]
  have p : 0 < m := lt_of_lt_of_le (by positivity) k
  have y : 4*t*H ≤ t/H*m := by
    rw [div_mul_eq_mul_div,le_div_iff₀ z]
    linarith only [mul_le_mul_of_nonneg_left k (show 0 ≤ t by linarith only [a])]
  rw [sub_lt_iff_lt_add,div_lt_iff₀ p]
  unfold target
  linarith only [mul_pos (show 0 < t by linarith only [a]) z,y,weighted a b c v,log_ratio p d.le,congrArg (fun z => z*m) l]


variable {r : ℕ} {U : Finset ℕ} {F : CubeFamily ℕ}

lemma volume_log (r : ℕ) :
    2*(r:ℝ)+4 = lg (16/5)+lg (5*((2:ℝ)^r)^2) := by
  rw [← log_prod (by norm_num) (by positivity),
    show (16:ℝ)/5*(5*(2^r)^2) = 2^(2*r+4) by
      rw [pow_add,two_mul,pow_add]
      ring,
    log_dyadic]
  norm_num

lemma Example.size (h : Example r U F) :
    3*(#F:ℝ)+10*2^r=15*(2^r:ℝ)^2+1 := by
  have c : 3*(#F:ℝ)+10*2^r=15*2^(2*r)+1 := by exact_mod_cast h.count
  rwa [two_mul,pow_add,← sq] at c

lemma base_large (v : 4 ≤ r) : 16 ≤ (2:ℝ)^r := by
  exact_mod_cast (show 16 ≤ 2^r from le_trans (by decide : 16 ≤ 2^4)
    (Nat.pow_le_pow_right (by decide) v))

theorem Example.rate (h : Example r U F) (v : 4 ≤ r) :
    ClassAverage.gap F < target/2+r/2^r := by
  have z := h.total
  rw [two_mul r,pow_add,← sq] at z
  exact error (by exact_mod_cast v) (base_large v) h.size z (volume_log r)

theorem Example.parameters (h : Example r U F) (v : 4 ≤ r) :
    r ≤ #F ∧ (2:ℝ)^#U ≤ 37/10*#F ∧ (#F:ℝ) < 5/16*2^#U := by
  have k := base_large v
  obtain ⟨a,b,c⟩ := window k h.size
  have q : (2:ℝ)^#U = 16*(2^r:ℝ)^2 := by
    rw [h.dim,pow_add,two_mul r,pow_add]
    ring
  rw [q]
  have t : (r:ℝ) ≤ 2^r := by exact_mod_cast (Nat.lt_two_pow_self (n:=r)).le
  have g : (r:ℝ) ≤ #F := by nlinarith only [a,k,t]
  exact ⟨by exact_mod_cast g,c,by linarith only [b]⟩

end Frankl.DenseLimit
