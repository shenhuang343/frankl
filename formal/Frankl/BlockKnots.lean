module

public import Frankl.BlockAssembly

/-!
# Closing the gap between reciprocal densities five and 39/5
-/

@[expose] public section
namespace Frankl.SmallBlocks
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma knot57 : 118/47 ≤ lg (57/10) :=
  power_lower 57 10 118 47 (by norm_num) (by decide) (by decide) (by decide +kernel)

lemma knot64 : 1+lg (16/5) = lg (32/5) := by
  have e := log_dyadic 1
  norm_num at e
  rw [show (32/5:ℝ)=2*(16/5) by norm_num,log_prod (by norm_num) (by norm_num),e]

lemma knot78 : 649/219 ≤ lg (39/5) :=
  power_lower 39 5 649 219 (by norm_num) (by decide) (by decide) (by decide +kernel)

lemma interpolate {n : ℕ} {m w : ℝ} (z : Zone (2^n) m ((n:ℝ)*m-2*w))
    (lo : 5*m ≤ 2^n) (hi : 2^n ≤ 39/5*m) :
    m*lg m+DenseLimit.target*m < 2*w := by
  have p : 0 < m := by linarith only [hi,show (0:ℝ) < 2^n by positivity]
  rcases le_total (2^n) (57/10*m) with h|h
  · exact start_line p (by norm_num) (by norm_num) lo h knot5 knot57
      (by norm_num) (by norm_num) z.first.le
  rcases le_total (2^n) (32/5*m) with s|s
  · exact end_line p (by norm_num) (by norm_num) h s knot57 knot64.le
      (by linarith only [DenseLimit.target_upper]) (by unfold DenseLimit.target;linarith) z.middle
  exact end_line p (by norm_num) (by norm_num) s hi knot64.le knot78
    (by unfold DenseLimit.target;linarith) (by linarith only [DenseLimit.target_upper]) z.last

omit [DecidableEq α] in
lemma out_of_gap (p : 0 < #P) (e : DenseLimit.target/2 < ClassAverage.gap P) :
    (#P:ℝ)*lg #P+DenseLimit.target*#P < 2*AverageGap.mass P := by
  unfold ClassAverage.gap at e
  rw [lt_sub_iff_add_lt,lt_div_iff₀ (by exact_mod_cast p : (0:ℝ) < #P)] at e
  linarith only [e]

theorem intermediate (rule : Data α) (cl : Joined P)
    (r : Reduces P) (a : P ⊆ V.powerset) (p : 10 ≤ #P)
    (hi : (2:ℝ)^#V ≤ 39/5*#P) :
    (#P:ℝ)*lg #P+DenseLimit.target*#P < 2*AverageGap.mass P := by
  rcases le_total (2^#V) (5*(#P:ℝ)) with h|h
  · exact out_of_gap (by omega) (fifth rule.dense cl r a p h)
  have k : 6 ≤ #V := counts cl r V (by rwa [inter_eq_left.mpr a])
  rcases k.eq_or_lt with e|e
  · exact out_of_gap (by omega) (DenseLimit.dimension_six rule.dense cl r a e.symm p)
  exact interpolate (three_lines rule cl r a e) h hi


end Frankl.SmallBlocks
