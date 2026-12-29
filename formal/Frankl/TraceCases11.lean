module

public import Frankl.TraceCases10

/-!
# The linear comparisons in scale interval 2, part 2
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

variable {m N x y z a b c g : ℝ}

set_option maxHeartbeats 600000

lemma region51 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 2 (5/2) 0 (11/20) (3/4) 1 4 0 (21/2) 0) : g < m/4 := by
  have lineB := t.two (w.trans t.first.ordered) line4 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  linarith only [t.pos,h.dhi,h.ylo,t.second.ordered,lineB]

lemma region52 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 2 (5/2) (11/20) 1 0 1 4 0 (21/2) 0) : g < m/4 := by
  have bz := from_threshold t.second .p5 (by linarith only [h.bl])
  have lineB := t.two (w.trans t.first.ordered) line4 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  have rate := t.rest .s1 (by linarith only [t.pos,h.dlo])
  have weighted3 := rate.2.1 chart40 h.xlo h.xhi
  linarith only [t.pos,h.dhi,h.xlo,t.first.ordered,t.longY (w.trans t.first.ordered),bz,lineB,weighted3]

lemma region53 (t : Frame m N x y z a b c g) (w : x ≤ 9 ∧ 10 ≤ y)
    (h : Region m N x y z 2 (5/2) 0 1 0 1 4 8 8 0) : g < m/4 := by
  have ap9 := slab1 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p1 (by linarith only [h.bl])
  have bw := t.second.early (by linarith only [h.bl,t.second.small,t.second.ordered])
  have lineB := t.two w.2 line4 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  have rate := t.rest .s1 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dlo,(t.shortX w.1).1,(t.shortX w.1).2,ap9,bz,bw,lineB,rate.1]

lemma region54 (t : Frame m N x y z a b c g) (w : x ≤ 9 ∧ 10 ≤ y)
    (h : Region m N x y z 2 (5/2) 0 1 0 1 8 0 8 12) : g < m/4 := by
  have aw := t.first.early (by linarith only [h.al,t.first.small,t.first.ordered])
  have bp8 := slab29 t.second h.bl (h.bu.resolve_left (by norm_num))
  have lineB := t.two w.2 line4 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  have rate := t.rest .s1 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.xlo,(t.shortX w.1).2,h.al,aw,(h.bu.resolve_left (by norm_num)),bp8,lineB,rate.1]

lemma region55 (t : Frame m N x y z a b c g) (w : x ≤ 9 ∧ 10 ≤ y)
    (h : Region m N x y z 2 (5/2) 0 1 0 1 8 0 12 0) : g < m/4 := by
  have aw := t.first.early (by linarith only [h.al,t.first.small,t.first.ordered])
  have bz := from_threshold t.second .p8 (by linarith only [h.bl])
  have lineB := t.two w.2 line4 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  have rate := t.rest .s1 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dhi,h.xlo,(t.shortX w.1).2,aw,h.bl,bz,lineB,rate.1]

lemma region56 (t : Frame m N x y z a b c g) (w : y ≤ 9)
    (h : Region m N x y z 2 (5/2) 0 1 0 1 4 0 8 0) : g < m/4 := by
  have bw := t.second.early (by linarith only [h.bl,t.second.small,t.second.ordered])
  have rate := t.rest .s1 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.ylo,t.endZ,(t.shortY w).2,bw,rate.1]

end Frankl.WeightedGap
