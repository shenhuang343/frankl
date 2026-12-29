module

public import Frankl.TraceRegion

/-!
# The linear comparisons in scale interval 1, part 1
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

variable {m N x y z a b c g : ℝ}

set_option maxHeartbeats 600000

lemma region0 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 0 1 0 1 (7/2) 0 7 (17/2)) : g < m/4 := by
  have bp8 := slab20 t.second h.bl (h.bu.resolve_left (by norm_num))
  have lineB := t.two (w.trans t.first.ordered) line3 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dlo,t.longY (w.trans t.first.ordered),(h.bu.resolve_left (by norm_num)),bp8,lineB,rate.1]

lemma region1 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 0 1 0 1 (7/2) 0 (17/2) 9) : g < m/4 := by
  have bp7 := slab32 t.second h.bl (h.bu.resolve_left (by norm_num))
  have lineB := t.two (w.trans t.first.ordered) line3 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dlo,t.longY (w.trans t.first.ordered),(h.bu.resolve_left (by norm_num)),bp7,lineB,rate.1]

lemma region2 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 0 (1/2) 0 (3/10) (7/2) 0 9 0) : g < m/4 := by
  have bw := t.second.early (by linarith only [h.bl,t.second.small,t.second.ordered])
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dhi,h.yhi,t.longY (w.trans t.first.ordered),h.bl,bw,rate.1]

lemma region3 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 0 (1/2) (3/10) (13/20) (7/2) 5 9 0) : g < m/4 := by
  have lineB := t.two (w.trans t.first.ordered) line3 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  linarith only [t.pos,h.dlo,t.second.ordered,(h.au.resolve_left (by norm_num)),lineB]

lemma region4 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 0 (1/2) (3/10) (11/20) 5 0 9 10) : g < m/4 := by
  have bp6 := slab35 t.second h.bl (h.bu.resolve_left (by norm_num))
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  have weighted2 := rate.2.2 chart8 h.ylo h.yhi
  linarith only [t.pos,h.dlo,h.yhi,t.longY (w.trans t.first.ordered),(h.bu.resolve_left (by norm_num)),bp6,weighted2]

lemma region5 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 0 (1/2) (11/20) (13/20) 5 0 9 10) : g < m/4 := by
  have bp6 := slab35 t.second h.bl (h.bu.resolve_left (by norm_num))
  have lineB := t.two (w.trans t.first.ordered) line3 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  have weighted3 := rate.2.2 chart39 h.ylo h.yhi
  linarith only [t.pos,h.dlo,t.longY (w.trans t.first.ordered),(h.bu.resolve_left (by norm_num)),bp6,lineB,weighted3]

lemma region6 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 0 (1/2) (3/10) (7/20) 5 0 10 11) : g < m/4 := by
  have bp10 := slab36 t.second h.bl (h.bu.resolve_left (by norm_num))
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dlo,h.yhi,t.longY (w.trans t.first.ordered),(h.bu.resolve_left (by norm_num)),bp10,rate.1]

lemma region7 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 0 (1/2) (3/10) (7/20) 5 0 11 0) : g < m/4 := by
  have bz := from_threshold t.second .p6 (by linarith only [h.bl])
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dhi,h.yhi,t.longY (w.trans t.first.ordered),h.bl,bz,rate.1]

lemma region8 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 0 (1/4) (7/20) (13/20) 5 6 10 0) : g < m/4 := by
  have ap7 := slab3 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p4 (by linarith only [h.bl])
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  have weighted3 := rate.2.2 chart20 h.ylo h.yhi
  linarith only [t.pos,h.dlo,h.xhi,t.second.ordered,t.longX w,(h.au.resolve_left (by norm_num)),ap7,bz,weighted3]

lemma region9 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 (1/4) (1/2) (7/20) (13/20) 5 6 10 0) : g < m/4 := by
  have ap4 := slab2 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p4 (by linarith only [h.bl])
  have lineB := t.two (w.trans t.first.ordered) line3 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  have weighted4 := rate.2.1 chart5 h.xlo h.xhi
  have weighted5 := rate.2.2 chart21 h.ylo h.yhi
  linarith only [t.pos,h.dlo,t.longX w,(h.au.resolve_left (by norm_num)),ap4,bz,lineB,weighted4,weighted5]

lemma region10 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 0 (1/4) (7/20) (13/20) 6 11 10 0) : g < m/4 := by
  have ap7 := slab12 t.first h.al (h.au.resolve_left (by norm_num))
  have bw := t.second.early (by linarith only [h.bl,t.second.small,t.second.ordered])
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dlo,h.xhi,h.ylo,t.longX w,ap7,h.bl,bw,rate.1]

lemma region11 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 (1/4) (7/20) (7/20) (13/20) 6 (15/2) 10 (23/2)) : g < m/4 := by
  have ap5 := slab9 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p4 (by linarith only [h.bl])
  have bp7 := slab38 t.second h.bl (h.bu.resolve_left (by norm_num))
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  have weighted4 := rate.2.1 chart0 h.xlo h.xhi
  linarith only [t.pos,h.dlo,t.longX w,ap5,(h.bu.resolve_left (by norm_num)),bz,bp7,rate.1,weighted4]

lemma region12 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 (7/20) (1/2) (7/20) (13/20) 6 (15/2) 10 (23/2)) : g < m/4 := by
  have ap5 := slab9 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p4 (by linarith only [h.bl])
  have bp7 := slab38 t.second h.bl (h.bu.resolve_left (by norm_num))
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  have weighted4 := rate.2.1 chart14 h.xlo h.xhi
  linarith only [t.pos,h.dlo,t.longX w,t.longY (w.trans t.first.ordered),ap5,(h.bu.resolve_left (by norm_num)),bz,bp7,weighted4]

lemma region13 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 (1/4) (1/2) (7/20) (13/20) (15/2) 11 10 (23/2)) : g < m/4 := by
  have ap5 := slab23 t.first h.al (h.au.resolve_left (by norm_num))
  have bp8 := slab39 t.second h.bl (h.bu.resolve_left (by norm_num))
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  have weighted3 := rate.2.1 chart4 h.xlo h.xhi
  linarith only [t.pos,t.longX w,t.longY (w.trans t.first.ordered),h.al,ap5,(h.bu.resolve_left (by norm_num)),bp8,rate.1,weighted3]

lemma region14 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 (1/4) (2/5) (7/20) (13/20) 6 (15/2) (23/2) 0) : g < m/4 := by
  have ap5 := slab9 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p7 (by linarith only [h.bl])
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  have weighted3 := rate.2.1 chart3 h.xlo h.xhi
  linarith only [t.pos,h.dlo,t.longX w,(h.au.resolve_left (by norm_num)),ap5,h.bl,bz,rate.1,weighted3]

lemma region15 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 (1/4) (7/20) (7/20) (13/20) (15/2) 11 (23/2) (25/2)) : g < m/4 := by
  have ap5 := slab23 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p7 (by linarith only [h.bl])
  have bp8 := slab45 t.second h.bl (h.bu.resolve_left (by norm_num))
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dlo,h.xhi,t.longX w,ap5,(h.bu.resolve_left (by norm_num)),bz,bp8,rate.1]

end Frankl.WeightedGap
