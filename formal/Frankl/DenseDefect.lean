module

public import Frankl.MiddleDefect

/-!
# Stability throughout the finite range of reciprocal densities
-/

@[expose] public section
namespace Frankl.MeanStability
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

lemma central {n : ℕ} {m w : ℝ} (d : Bounds (2^n) m ((n:ℝ)*m-2*w))
    (lo : 37/10*m ≤ 2^n) (hi : 2^n ≤ 5*m) :
    Above m w := by
  have p : 0 < m := by linarith only [hi,show (0:ℝ) < 2^n by positivity]
  rcases le_total (2^n) (39/10*m) with e|e
  · exact away p (by norm_num) (by norm_num) lo e knot37 knot39
      (by norm_num) (by norm_num) d.early
  rcases le_total (2^n) (83/20*m) with f|f
  · exact away p (by norm_num) (by norm_num) e f knot39 knot83
      (by norm_num) (by norm_num) d.main
  exact away p (by norm_num) (by norm_num) f hi knot83 knot5
    (by norm_num) (by norm_num) d.last


theorem finite_range (rule : Data α) (cl : Joined P) (r : Reduces P)
    (m : P ⊆ V.powerset) (k : 7 ≤ #V) (t : 10 ≤ #P)
    (hi : (2:ℝ)^#V ≤ 39/5*#P) : Concentrated P V := by
  have a : 0 < (#P:ℝ) := by exact_mod_cast (show 0 < #P by omega)
  have all_rows (n : Near (2^#V) #P #P (AverageGap.mass P)) : Concentrated P V := by
    refine ⟨V,Subset.rfl,?_⟩
    rwa [inter_eq_left.mpr m]
  rcases le_total (2^#V) (16/5*(#P:ℝ)) with g|g
  · have h := four cl r V (by omega)
    rw [inter_eq_left.mpr m] at h
    exact all_rows (retain_left h.1 g h.2)
  rcases le_total (2^#V) (37/10*(#P:ℝ)) with h|h
  · have f := DenseLimit.support rule.dense.first cl r V (by omega)
    rw [inter_eq_left.mpr m] at f
    exact all_rows (retain_right g h f)
  rcases le_total (2^#V) (5*(#P:ℝ)) with f|f
  · have v := region rule.dense cl r V k
    rw [inter_eq_left.mpr m] at v
    exact trivial_case t (central v h f)
  have z := three_lines rule cl r m k
  rcases le_total (2^#V) (57/10*(#P:ℝ)) with e|e
  · exact trivial_case t (away a (by norm_num) (by norm_num) f e knot5 knot57
      (by norm_num) (by norm_num) z.first.le)
  rcases le_total (2^#V) (13/2*(#P:ℝ)) with o|o
  · exact split rule cl r m k t e o
  exact trivial_case t (away a (by norm_num) (by norm_num) o hi knot65 knot78
    (by norm_num) (by norm_num) z.last.le)


end Frankl.MeanStability
