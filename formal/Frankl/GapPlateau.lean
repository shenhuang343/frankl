module

public import Frankl.GapSpectrum

/-!
# Constant lower envelopes on intervals of density thresholds
-/

@[expose] public section
namespace Frankl.SharpGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean DenseLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {m q N w ρ x y : ℝ} {s : ℕ}

lemma scaled_log (p : 0 < m) (a : 0 < N) (b : 0 < q) :
    q*N*log 2*(lg (N/m)-lg (1/q)) ≥ q*N-m := by
  have h := log_le_sub_one_of_pos (div_pos p (mul_pos b a))
  rw [log_div p.ne' (by positivity),log_mul b.ne' a.ne'] at h
  have z := mul_le_mul_of_nonneg_left h (mul_pos b a).le
  rw [mul_sub (q*N) (_ / _),mul_div_cancel₀ _ (mul_pos b a).ne'] at z
  unfold lg
  rw [log_div a.ne' p.ne',log_div one_ne_zero b.ne',log_one]
  have t := ln
  field_simp
  linarith only [z]

lemma line_log (p : 0 < m) (a : 0 < N) (b : 0 < q)
    (h : 0 ≤ 2/3-ρ*q) (t : 7/10*(2/3-ρ*q)*N ≤ m) (u : m ≤ q*N) :
    (2/3-ρ*q)*(q*N-m) ≤ q*m*(lg (N/m)-lg (1/q)) := by
  have l := mul_le_mul_of_nonneg_left
    (show log 2 ≤ 7/10 by linarith only [log_two_lt_d9])
    (mul_nonneg h a.le)
  have f : (2/3-ρ*q)*N*log 2 ≤ m := by linarith only [l,t]
  have z := mul_le_mul_of_nonneg_right f (sub_nonneg.mpr u)
  have g := mul_le_mul_of_nonneg_left (scaled_log p a b) p.le
  apply le_of_mul_le_mul_right _ (mul_pos a ln)
  linarith only [z,g]

lemma constant (p : 0 < m) (b : 0 < q)
    (h : 0 ≤ 2/3-ρ*q) (t : 7/10*(2/3-ρ*q)*2^s ≤ m) (u : m ≤ q*2^s)
    (f : ((s:ℝ)+4)*m-2*w+ρ*(q*2^s-m) < 2/3*2^s) :
    shape (1/q) < w/m-lg m/2 := by
  have l := line_log p (by positivity) b h t u
  rw [log_width _ p] at l
  unfold shape
  field_simp
  linarith only [mul_lt_mul_of_pos_left f b,l]



noncomputable def threshold : ℕ → ℝ
  | 0 => 10/37
  | k+1 => (3*density k+density (k+1))/4

lemma next_density (k : ℕ) : density (k+1) = (1+density k)/4 := by
  rw [← reaches,← reaches,show k+1+2=k+2+1 by omega,advance (k+2)]

lemma threshold_range (k : ℕ) : 0 < threshold k ∧ threshold k < density k := by
  cases k with
  | zero => norm_num [threshold,density_first]
  | succ k =>
    rw [threshold,next_density]
    constructor <;> linarith only [(interval k).1,(interval k).2]

lemma first_constant (p : 0 < m) (t : threshold 0*2^s ≤ m) (u : m ≤ density 0*2^s)
    (v : Between 0 (2^s) m (((s:ℝ)+4)*m-2*w)) :
    shape (1/density 0) < w/m-lg m/2 := by
  rw [threshold] at t
  rw [density_first] at u ⊢
  unfold Between at v
  rw [reaches,density_first,show step (0+1) = 1/4 by rw [advance,start];norm_num] at v
  have a : 0 < (2:ℝ)^s := by positivity
  apply constant (ρ:=9/10) p (by norm_num) (by norm_num) _ u
  · rcases v with h|h <;> linarith only [t,u,a,h]
  linarith only [a,t]

lemma next_constant (k : ℕ) (p : 0 < m) (t : threshold (k+1)*2^s ≤ m)
    (u : m ≤ density (k+1)*2^s)
    (v : Between (k+1) (2^s) m (((s:ℝ)+4)*m-2*w)) :
    shape (1/density (k+1)) < w/m-lg m/2 := by
  rw [threshold] at t
  unfold Between at v
  rw [show k+1+1=k+2 by rfl,reaches k,reaches (k+1)] at v
  have q := interval (k+1)
  apply constant (ρ:=2/3) p (by linarith only [q.1]) (by linarith only [q.2]) _ u
  · rcases v with h|h <;> linarith only [t,u,h]
  rw [next_density] at t ⊢
  have a : (0:ℝ) < 2^s := by positivity
  linarith only [t,mul_le_mul_of_nonneg_right (interval k).1 a.le,a]

theorem plateau (cl : Joined P) (r : Reduces P) (a : P ⊆ V.powerset) (s : 6 ≤ #V)
    (k : ℕ) (d : threshold k*2^#V ≤ #P) :
    shape (1/density k) < ClassAverage.gap P := by
  have u : (0:ℝ) < #P := lt_of_lt_of_le (mul_pos (threshold_range k).1 (by positivity)) d
  rcases le_total (density k*2^#V) (#P:ℝ) with h|h
  · have m : 2 ≤ #P := by
      have l : 64 ≤ (2:ℝ)^#V := by
        exact_mod_cast (show 64 ≤ 2^#V from le_trans (by decide : 64 ≤ 2^6)
          (Nat.pow_le_pow_right (by decide) s))
      exact_mod_cast (show (2:ℝ) ≤ #P by
        linarith only [h,l,mul_le_mul_of_nonneg_right (interval k).1
          (show 0 ≤ (2:ℝ)^#V by positivity)])
    exact strict_lower cl r a m k h
  have f := separate cl r a s k
  cases k with
  | zero => exact first_constant u d h f
  | succ k => exact next_constant k u d h f


end Frankl.SharpGap
