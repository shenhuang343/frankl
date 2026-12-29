module

public import Frankl.TraceCases00

/-!
# The linear comparisons in scale interval 1, part 2
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

variable {m N x y z a b c g : ℝ}

set_option maxHeartbeats 600000

lemma region16 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 (7/20) (2/5) (7/20) (13/20) (15/2) 11 (23/2) (25/2)) : g < m/4 := by
  have ap5 := slab23 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p7 (by linarith only [h.bl])
  have bp8 := slab45 t.second h.bl (h.bu.resolve_left (by norm_num))
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  have weighted4 := rate.2.1 chart13 h.xlo h.xhi
  linarith only [t.pos,t.longX w,t.longY (w.trans t.first.ordered),ap5,(h.bu.resolve_left (by norm_num)),bz,bp8,rate.1,weighted4]

lemma region17 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 (1/4) (2/5) (7/20) (13/20) (15/2) 8 (25/2) 0) : g < m/4 := by
  have ap5 := slab22 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p9 (by linarith only [h.bl])
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  have weighted3 := rate.2.1 chart2 h.xlo h.xhi
  linarith only [t.pos,t.longX w,t.longY (w.trans t.first.ordered),(h.au.resolve_left (by norm_num)),ap5,h.bl,bz,rate.1,weighted3]

lemma region18 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 (1/4) (7/20) (7/20) (13/20) 8 (17/2) (25/2) 0) : g < m/4 := by
  have az := from_threshold t.first .p1 (by linarith only [h.al])
  have ap5 := slab24 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p9 (by linarith only [h.bl])
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dlo,h.xhi,t.longX w,az,ap5,h.bl,bz,rate.1]

lemma region19 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) (29/16) (7/20) (2/5) (7/20) (13/20) 8 (17/2) (25/2) (27/2)) : g < m/4 := by
  have az := from_threshold t.first .p1 (by linarith only [h.al])
  have bz := from_threshold t.second .p9 (by linarith only [h.bl])
  have bp8 := slab49 t.second h.bl (h.bu.resolve_left (by norm_num))
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  have weighted4 := rate.2.1 chart11 h.xlo h.xhi
  linarith only [t.pos,h.dhi,t.longX w,h.al,az,bz,bp8,rate.1,weighted4]

lemma region20 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (29/16) 2 (7/20) (2/5) (7/20) (13/20) 8 (17/2) (25/2) (27/2)) : g < m/4 := by
  have az := from_threshold t.first .p1 (by linarith only [h.al])
  have ap5 := slab24 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p9 (by linarith only [h.bl])
  have bp8 := slab49 t.second h.bl (h.bu.resolve_left (by norm_num))
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  have weighted5 := rate.2.1 chart12 h.xlo h.xhi
  linarith only [t.pos,t.longX w,az,ap5,(h.bu.resolve_left (by norm_num)),bz,bp8,rate.1,weighted5]

lemma region21 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 (7/20) (2/5) (7/20) (13/20) 8 (17/2) (27/2) 0) : g < m/4 := by
  have az := from_threshold t.first .p1 (by linarith only [h.al])
  have ap5 := slab24 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p10 (by linarith only [h.bl])
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  have weighted4 := rate.2.1 chart9 h.xlo h.xhi
  have weighted5 := rate.2.1 chart10 h.xlo h.xhi
  linarith only [t.pos,h.dhi,t.longX w,az,ap5,bz,rate.1,weighted4,weighted5]

lemma region22 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 (1/4) (2/5) (7/20) (13/20) (17/2) 11 (25/2) 0) : g < m/4 := by
  have az := from_threshold t.first .p2 (by linarith only [h.al])
  have bz := from_threshold t.second .p9 (by linarith only [h.bl])
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  have weighted3 := rate.2.1 chart3 h.xlo h.xhi
  linarith only [t.pos,h.dhi,t.longX w,h.al,az,h.bl,bz,rate.1,weighted3]

lemma region23 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 (2/5) (1/2) (7/20) (13/20) 6 11 (23/2) 12) : g < m/4 := by
  have bz := from_threshold t.second .p7 (by linarith only [h.bl])
  have bp7 := slab44 t.second h.bl (h.bu.resolve_left (by norm_num))
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  have weighted3 := rate.2.1 chart29 h.xlo h.xhi
  linarith only [t.pos,h.dhi,h.xlo,t.longY (w.trans t.first.ordered),(h.bu.resolve_left (by norm_num)),bz,bp7,weighted3]

lemma region24 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 (2/5) (1/2) (7/20) (13/20) 6 11 12 0) : g < m/4 := by
  have ap5 := slab11 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p8 (by linarith only [h.bl])
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  have weighted3 := rate.2.1 chart27 h.xlo h.xhi
  have weighted4 := rate.2.1 chart28 h.xlo h.xhi
  linarith only [t.pos,h.dhi,h.xlo,t.longX w,t.longY (w.trans t.first.ordered),ap5,bz,weighted3,weighted4]

lemma region25 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 0 (1/2) (7/20) (13/20) 11 0 10 11) : g < m/4 := by
  have bp12 := slab37 t.second h.bl (h.bu.resolve_left (by norm_num))
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.ylo,t.longY (w.trans t.first.ordered),h.al,(h.bu.resolve_left (by norm_num)),bp12,rate.1]

lemma region26 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 0 (1/2) (7/20) (13/20) 11 0 11 0) : g < m/4 := by
  have az := from_threshold t.first .p6 (by linarith only [h.al])
  have bz := from_threshold t.second .p6 (by linarith only [h.bl])
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dhi,t.first.ordered,t.longX w,h.al,az,h.bl,bz,rate.1]

lemma region27 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 0 (1/2) (13/20) 1 (7/2) 0 9 0) : g < m/4 := by
  have bz := from_threshold t.second .p3 (by linarith only [h.bl])
  have lineB := t.two (w.trans t.first.ordered) line3 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  have weighted3 := rate.2.2 chart42 h.ylo h.yhi
  linarith only [t.pos,h.dhi,h.ylo,t.longY (w.trans t.first.ordered),bz,lineB,weighted3]

lemma region28 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (7/4) 2 (1/2) 1 0 1 (7/2) 0 9 0) : g < m/4 := by
  have bz := from_threshold t.second .p3 (by linarith only [h.bl])
  have bw := t.second.early (by linarith only [h.bl,t.second.small,t.second.ordered])
  have lineB := t.two (w.trans t.first.ordered) line3 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  have weighted4 := rate.2.1 chart36 h.xlo h.xhi
  linarith only [t.pos,h.dhi,h.xlo,t.longY (w.trans t.first.ordered),bz,bw,lineB,weighted4]

lemma region29 (t : Frame m N x y z a b c g) (w : x ≤ 9 ∧ 10 ≤ y)
    (h : Region m N x y z (7/4) 2 0 1 0 1 (7/2) 0 7 8) : g < m/4 := by
  have bp8 := slab19 t.second h.bl (h.bu.resolve_left (by norm_num))
  have lineB := t.two w.2 line3 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dlo,t.longY w.2,(h.bu.resolve_left (by norm_num)),bp8,lineB,rate.1]

lemma region30 (t : Frame m N x y z a b c g) (w : x ≤ 9 ∧ 10 ≤ y)
    (h : Region m N x y z (7/4) 2 0 1 0 1 (7/2) (17/2) 8 0) : g < m/4 := by
  have ap8 := slab0 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p1 (by linarith only [h.bl])
  have bw := t.second.early (by linarith only [h.bl,t.second.small,t.second.ordered])
  have lineB := t.two w.2 line3 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dlo,(t.shortX w.1).1,(t.shortX w.1).2,ap8,bz,bw,lineB,rate.1]

lemma region31 (t : Frame m N x y z a b c g) (w : x ≤ 9 ∧ 10 ≤ y)
    (h : Region m N x y z (7/4) 2 0 1 0 1 (17/2) 0 8 12) : g < m/4 := by
  have aw := t.first.early (by linarith only [h.al,t.first.small,t.first.ordered])
  have bp9 := slab30 t.second h.bl (h.bu.resolve_left (by norm_num))
  have rate := t.rest .s0 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dlo,h.xlo,(t.shortX w.1).2,h.al,aw,(h.bu.resolve_left (by norm_num)),bp9,rate.1]

end Frankl.WeightedGap
