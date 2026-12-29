module

public import Frankl.TraceCases01

/-!
# The linear comparisons in scale interval 1, part 3
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

variable {m N x y z a b c g : ℝ}

set_option maxHeartbeats 600000

lemma region32 (t : Frame m N x y z a b c g) (w : x ≤ 9 ∧ 10 ≤ y)
    (h : Region m N x y z (7/4) 2 0 1 0 1 (17/2) 0 12 0) : g < m/4 := by
  have aw := t.first.early (by linarith only [h.al,t.first.small,t.first.ordered])
  have bz := from_threshold t.second .p8 (by linarith only [h.bl])
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dhi,h.xlo,(t.shortX w.1).2,h.al,aw,h.bl,bz,rate.1]

lemma region33 (t : Frame m N x y z a b c g) (w : y ≤ 9)
    (h : Region m N x y z (7/4) 2 0 1 0 1 (7/2) 0 7 9) : g < m/4 := by
  have bp16 := slab21 t.second h.bl (h.bu.resolve_left (by norm_num))
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dlo,(t.shortY w).1,(t.shortY w).2,(h.bu.resolve_left (by norm_num)),bp16,rate.1]

lemma region34 (t : Frame m N x y z a b c g) (w : y ≤ 9)
    (h : Region m N x y z (7/4) 2 0 1 0 1 (7/2) 0 9 0) : g < m/4 := by
  have bw := t.second.early (by linarith only [h.bl,t.second.small,t.second.ordered])
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dhi,h.ylo,(t.shortY w).2,h.bl,bw,rate.1]

end Frankl.WeightedGap
