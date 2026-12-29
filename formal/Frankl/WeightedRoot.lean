module

public import Frankl.TraceCover

/-!
# Proof of the new deficit bound for strict families
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {m N x y z a b c g : ℝ}

lemma group0 (t : Frame m N x y z a b c g)
    (lo : (7/4)*m ≤ N) (hi : N ≤ 2*m) : g < m/4 := by
  rcases t.countY with h|h
  · exact section02 t h lo hi
  rcases t.countX with k|k
  · exact section01 t ⟨k,h⟩ lo hi
  exact section00 t k lo hi

lemma group1 (t : Frame m N x y z a b c g)
    (lo : 2*m ≤ N) (hi : N ≤ (5/2)*m) : g < m/4 := by
  rcases t.countY with h|h
  · exact section12 t h lo hi
  rcases t.countX with k|k
  · exact section11 t ⟨k,h⟩ lo hi
  exact section10 t k lo hi

lemma group2 (t : Frame m N x y z a b c g)
    (lo : (5/2)*m ≤ N) (hi : N ≤ 3*m) : g < m/4 := by
  rcases t.countY with h|h
  · exact section22 t h lo hi
  rcases t.countX with k|k
  · exact section21 t ⟨k,h⟩ lo hi
  exact section20 t k lo hi

lemma group3 (t : Frame m N x y z a b c g)
    (lo : 3*m ≤ N) (hi : N ≤ (7/2)*m) : g < m/4 := by
  rcases t.countY with h|h
  · exact section32 t h lo hi
  rcases t.countX with k|k
  · exact section31 t ⟨k,h⟩ lo hi
  exact section30 t k lo hi

theorem Frame.finish (t : Frame m N x y z a b c g) : g < m/4 := by
  rcases le_total N (2*m) with h|h
  · exact group0 t t.bot h
  rcases le_total N (5/2*m) with k|k
  · exact group1 t h k
  rcases le_total N (3*m) with l|l
  · exact group2 t k l
  exact group3 t l t.top

theorem root_gap (rule : SmallBlocks.Data α) (cl : Joined P) (st : Strict P)
    (m : 5 ≤ #P) : (#P:ℝ)*lg #P + 15/4*#P < 2*AverageGap.mass P := by
  obtain ⟨N,x,y,z,a,b,c,f⟩ := model rule cl st m
  have k := f.finish
  unfold deficit SignedGap.gap at k
  linarith only [k]


end Frankl.WeightedGap
