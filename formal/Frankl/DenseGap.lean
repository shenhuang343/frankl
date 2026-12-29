module

public import Frankl.DenseEdge

/-!
# A sharp lower bound up to reciprocal density 37/10
-/

@[expose] public section
namespace Frankl.DenseLimit
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- Twice the candidate infimum. -/
noncomputable def target := 28/15 + lg (16/5)

lemma target_upper : target < 709/200 := by
  have h := log_le_log (by positivity) (by norm_num : (16/5:ℝ)^87 ≤ 2^146)
  rw [log_pow,log_pow] at h
  push_cast at h
  have e : lg (16/5) ≤ 146/87 := (div_le_iff₀ ln).mpr (by linarith only [h])
  unfold target
  linarith only [e]

lemma knot37 : 100/53 ≤ lg (37/10) := by
  have h := log_le_log (by positivity) (by norm_num : (2:ℝ)^100 ≤ (37/10)^53)
  rw [log_pow,log_pow] at h
  push_cast at h
  exact (le_div_iff₀ ln).mpr (by linarith only [h])

variable {n : ℕ} {m w d q l t u v : ℝ}

lemma end_line (pos : 0 < m) (left : 0 < l) (between : l < t)
    (low : l*m ≤ 2^n) (high : 2^n ≤ t*m)
    (lg₁ : u ≤ lg l) (lg₂ : v ≤ lg t)
    (first : d*l ≤ u+(q-target)) (last : d*t ≤ v+(q-target))
    (price : (n:ℝ)*m-2*w+q*m < d*2^n) :
    m*lg m+target*m < 2*w := by
  linarith only [line_secant pos left between low high lg₁ lg₂ first last,price]

lemma start_line (pos : 0 < m) (left : 0 < l) (between : l < t)
    (low : l*m ≤ 2^n) (high : 2^n ≤ t*m)
    (lg₁ : u ≤ lg l) (lg₂ : v ≤ lg t)
    (first : d*l ≤ u+(q-709/200)) (last : d*t ≤ v+(q-709/200))
    (price : (n:ℝ)*m-2*w+q*m ≤ d*2^n) :
    m*lg m+target*m < 2*w := by
  linarith only [line_secant pos left between low high lg₁ lg₂ first last,price,
    mul_lt_mul_of_pos_right target_upper pos]

lemma early (lo : 3*m ≤ 2^n) (hi : 2^n ≤ 16/5*m)
    (f : (n:ℝ)*m-2*w+4*m < 2/3*2^n) :
    m*lg m+target*m < 2*w := by
  have p : 0 < m := by linarith only [hi,show (0:ℝ) < 2^n by positivity]
  exact end_line p (by norm_num) (by norm_num) lo hi precise.1
    (le_refl (lg (16/5))) (by linarith only [target_upper]) (by unfold target;linarith) f

lemma next_line (lo : 16/5*m ≤ 2^n) (hi : 2^n ≤ 37/10*m)
    (f : (n:ℝ)*m-2*w+16/5*m < 5/12*2^n) :
    m*lg m+target*m < 2*w := by
  have p : 0 < m := by linarith only [hi,show (0:ℝ) < 2^n by positivity]
  exact end_line p (by norm_num) (by norm_num) lo hi (le_refl (lg (16/5)))
    knot37 (by unfold target;linarith) (by linarith only [target_upper]) f


theorem from_quarter (rule : QuarterMean.Rule α) : SmallFirst α := by
  intro V A B a b h s d f
  have g := rule.extra V A B a b h s d
  have z : 9*(#(FullRows.inside V B):ℝ) ≤ 2^#V := by exact_mod_cast f
  have r := g.q9y (by linarith only [z,show (0:ℝ) ≤ 2^#V by positivity])
  linarith only [g.q2,r,show (0:ℝ) ≤ 2^#V by positivity]

omit [DecidableEq α] in
lemma to_gap (p : 0 < #P)
    (e : (#P:ℝ)*lg #P+target*#P < 2*AverageGap.mass P) :
    target/2 < gap P := by
  unfold ClassAverage.gap
  rw [lt_sub_iff_add_lt,lt_div_iff₀ (by exact_mod_cast p : (0:ℝ) < #P)]
  linarith only [e]

theorem core (cl : Joined P) (r : Reduces P) (a : P ⊆ V.powerset) (s : 5 ≤ #V)
    (hi : (2:ℝ)^#V ≤ 16/5*#P) : target/2 < gap P := by
  have d := four cl r V s
  rw [inter_eq_left.mpr a] at d
  have v : 0 < (#P:ℝ) := by linarith only [hi,show (0:ℝ) < 2^#V by positivity]
  exact to_gap (by exact_mod_cast v) (early d.1 hi d.2)

theorem first_band (rule : SmallFirst α) (cl : Joined P) (r : Reduces P) (a : P ⊆ V.powerset)
    (s : 6 ≤ #V) (hi : (2:ℝ)^#V ≤ 37/10*#P) : target/2 < gap P := by
  rcases le_total (2^#V) (16/5*(#P:ℝ)) with h|h
  · exact core cl r a (by omega) h
  have f := support rule cl r V s
  rw [inter_eq_left.mpr a] at f
  have v : 0 < (#P:ℝ) := by linarith only [hi,show (0:ℝ) < 2^#V by positivity]
  exact to_gap (by exact_mod_cast v) (next_line h hi f)

end Frankl.DenseLimit
