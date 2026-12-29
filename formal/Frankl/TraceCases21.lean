module

public import Frankl.TraceCases20

/-!
# The linear comparisons in scale interval 3, part 2
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

variable {m N x y z a b c g : ℝ}

set_option maxHeartbeats 600000

lemma region73 (t : Frame m N x y z a b c g) (w : y ≤ 9)
    (h : Region m N x y z (5/2) 3 0 1 0 1 5 0 10 0) : g < m/4 := by
  have bw := t.second.early (by linarith only [h.bl,t.second.small,t.second.ordered])
  have rate := t.rest .s2 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.ylo,t.endZ,(t.shortY w).2,bw,rate.1]

end Frankl.WeightedGap
