module

public import Frankl.TraceCharts2

/-!
# The five pairs of bounds in each region
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

variable {m N x y z a b c g : ℝ}

structure Region (m N x y z d D L U R S G H J K : ℝ) : Prop where
  dlo : d*m ≤ N
  dhi : N ≤ D*m
  xlo : L*m ≤ x
  xhi : x ≤ U*m
  ylo : R*m ≤ y
  yhi : y ≤ S*m
  al : G*y ≤ 2*N
  au : H=0 ∨ 2*N ≤ H*y
  bl : J*z ≤ 2*(2*N)
  bu : K=0 ∨ 2*(2*N) ≤ K*z

lemma first_edges (t : Frame m N x y z a b c g) :
    0*m ≤ x ∧ x ≤ 1*m ∧ 0*m ≤ y ∧ y ≤ 1*m := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [t.first.small,t.first.ordered,t.second.ordered,t.endZ]

end Frankl.WeightedGap
