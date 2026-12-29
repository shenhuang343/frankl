module

public import Frankl.TraceCases11

/-!
# The linear comparisons in scale interval 3, part 1
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

variable {m N x y z a b c g : ℝ}

set_option maxHeartbeats 600000

lemma region57 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (5/2) 3 0 1 0 1 5 0 10 12) : g < m/4 := by
  have bp8 := slab40 t.second h.bl (h.bu.resolve_left (by norm_num))
  have lineB := t.two (w.trans t.first.ordered) line5 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  have rate := t.rest .s2 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dlo,t.longY (w.trans t.first.ordered),(h.bu.resolve_left (by norm_num)),bp8,lineB,rate.1]

lemma region58 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (5/2) 3 0 1 0 (7/20) 5 0 12 0) : g < m/4 := by
  have bz := from_threshold t.second .p8 (by linarith only [h.bl])
  have rate := t.rest .s2 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.yhi,t.endZ,t.longY (w.trans t.first.ordered),bz,rate.1]

lemma region59 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (5/2) 3 0 (7/20) (7/20) (3/4) 5 9 12 0) : g < m/4 := by
  have ap7 := slab6 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p8 (by linarith only [h.bl])
  have rate := t.rest .s2 (by linarith only [t.pos,h.dlo])
  have weighted3 := rate.2.2 chart23 h.ylo h.yhi
  linarith only [t.pos,h.dlo,h.xhi,t.longX w,(h.au.resolve_left (by norm_num)),ap7,bz,rate.1,weighted3]

lemma region60 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (5/2) 3 (7/20) (1/2) (7/20) (3/4) 5 9 12 0) : g < m/4 := by
  have ap5 := slab5 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p8 (by linarith only [h.bl])
  have rate := t.rest .s2 (by linarith only [t.pos,h.dlo])
  have weighted3 := rate.2.1 chart16 h.xlo h.xhi
  linarith only [t.pos,h.dlo,t.longX w,t.longY (w.trans t.first.ordered),(h.au.resolve_left (by norm_num)),ap5,h.bl,bz,weighted3]

lemma region61 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (5/2) 3 0 (1/2) (7/20) (3/4) 9 0 12 (27/2)) : g < m/4 := by
  have az := from_threshold t.first .p3 (by linarith only [h.al])
  have bp9 := slab48 t.second h.bl (h.bu.resolve_left (by norm_num))
  have rate := t.rest .s2 (by linarith only [t.pos,h.dlo])
  have weighted3 := rate.2.2 chart22 h.ylo h.yhi
  linarith only [t.pos,h.xhi,t.longX w,h.al,az,(h.bu.resolve_left (by norm_num)),bp9,rate.1,weighted3]

lemma region62 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (5/2) 3 0 (7/20) (7/20) (3/4) 9 0 (27/2) 0) : g < m/4 := by
  have aw := t.first.early (by linarith only [h.al,t.first.small,t.first.ordered])
  have bz := from_threshold t.second .p10 (by linarith only [h.bl])
  have rate := t.rest .s2 (by linarith only [t.pos,h.dlo])
  have weighted3 := rate.2.2 chart22 h.ylo h.yhi
  linarith only [t.pos,h.dhi,h.xhi,t.longX w,aw,h.bl,bz,rate.1,weighted3]

lemma region63 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (5/2) 3 (7/20) (1/2) (7/20) (3/4) 9 10 (27/2) 0) : g < m/4 := by
  have az := from_threshold t.first .p3 (by linarith only [h.al])
  have ap6 := slab35 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p10 (by linarith only [h.bl])
  have rate := t.rest .s2 (by linarith only [t.pos,h.dlo])
  have weighted4 := rate.2.1 chart15 h.xlo h.xhi
  have weighted5 := rate.2.1 chart16 h.xlo h.xhi
  linarith only [t.pos,t.longX w,(h.au.resolve_left (by norm_num)),az,ap6,bz,rate.1,weighted4,weighted5]

lemma region64 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (5/2) 3 (7/20) (1/2) (7/20) (3/4) 10 0 (27/2) (29/2)) : g < m/4 := by
  have az := from_threshold t.first .p4 (by linarith only [h.al])
  have bp10 := slab51 t.second h.bl (h.bu.resolve_left (by norm_num))
  have rate := t.rest .s2 (by linarith only [t.pos,h.dlo])
  have weighted3 := rate.2.1 chart17 h.xlo h.xhi
  linarith only [t.pos,h.dhi,t.longX w,h.al,az,(h.bu.resolve_left (by norm_num)),bp10,rate.1,weighted3]

lemma region65 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (5/2) 3 (7/20) (1/2) (7/20) (3/4) 10 0 (29/2) 0) : g < m/4 := by
  have az := from_threshold t.first .p4 (by linarith only [h.al])
  have bz := from_threshold t.second .p11 (by linarith only [h.bl])
  have rate := t.rest .s2 (by linarith only [t.pos,h.dlo])
  have weighted3 := rate.2.1 chart15 h.xlo h.xhi
  have weighted4 := rate.2.1 chart16 h.xlo h.xhi
  linarith only [t.pos,h.dhi,t.longX w,h.al,az,bz,rate.1,weighted3,weighted4]

lemma region66 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (5/2) 3 (1/2) 1 (7/20) (3/4) 5 0 12 (27/2)) : g < m/4 := by
  have bz := from_threshold t.second .p8 (by linarith only [h.bl])
  have bp8 := slab47 t.second h.bl (h.bu.resolve_left (by norm_num))
  have lineB := t.two (w.trans t.first.ordered) line5 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  have rate := t.rest .s2 (by linarith only [t.pos,h.dlo])
  have weighted4 := rate.2.1 chart38 h.xlo h.xhi
  linarith only [t.pos,h.xlo,t.longY (w.trans t.first.ordered),(h.bu.resolve_left (by norm_num)),bz,bp8,lineB,weighted4]

lemma region67 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (5/2) 3 (1/2) 1 (7/20) (3/4) 5 (17/2) (27/2) 0) : g < m/4 := by
  have ap5 := slab4 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p10 (by linarith only [h.bl])
  have lineA := t.one w line1 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  have rate := t.rest .s2 (by linarith only [t.pos,h.dlo])
  have weighted4 := rate.2.1 chart37 h.xlo h.xhi
  linarith only [t.pos,t.longX w,t.longY (w.trans t.first.ordered),(h.au.resolve_left (by norm_num)),ap5,h.bl,bz,lineA,weighted4]

lemma region68 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (5/2) 3 (1/2) 1 (7/20) (3/4) (17/2) 0 (27/2) 0) : g < m/4 := by
  have az := from_threshold t.first .p2 (by linarith only [h.al])
  have bz := from_threshold t.second .p10 (by linarith only [h.bl])
  have rate := t.rest .s2 (by linarith only [t.pos,h.dlo])
  have weighted3 := rate.2.1 chart37 h.xlo h.xhi
  have weighted4 := rate.2.1 chart38 h.xlo h.xhi
  linarith only [t.pos,h.dhi,h.xlo,t.first.ordered,t.longX w,az,bz,weighted3,weighted4]

lemma region69 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z (5/2) 3 0 1 (3/4) 1 5 0 12 0) : g < m/4 := by
  have lineB := t.two (w.trans t.first.ordered) line5 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  linarith only [t.pos,h.dhi,h.ylo,t.second.ordered,lineB]

lemma region70 (t : Frame m N x y z a b c g) (w : x ≤ 9 ∧ 10 ≤ y)
    (h : Region m N x y z (5/2) 3 0 1 0 1 5 (23/2) 10 0) : g < m/4 := by
  have ap10 := slab7 t.first h.al (h.au.resolve_left (by norm_num))
  have bw := t.second.early (by linarith only [h.bl,t.second.small,t.second.ordered])
  have lineB := t.two w.2 line5 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  have rate := t.rest .s2 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dlo,t.endZ,(t.shortX w.1).1,(t.shortX w.1).2,ap10,bw,lineB,rate.1]

lemma region71 (t : Frame m N x y z a b c g) (w : x ≤ 9 ∧ 10 ≤ y)
    (h : Region m N x y z (5/2) 3 0 1 0 1 (23/2) (27/2) 10 0) : g < m/4 := by
  have ap10 := slab46 t.first h.al (h.au.resolve_left (by norm_num))
  have bw := t.second.early (by linarith only [h.bl,t.second.small,t.second.ordered])
  have rate := t.rest .s2 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dlo,t.endZ,(t.shortX w.1).1,(t.shortX w.1).2,(h.au.resolve_left (by norm_num)),ap10,bw,rate.1]

lemma region72 (t : Frame m N x y z a b c g) (w : x ≤ 9 ∧ 10 ≤ y)
    (h : Region m N x y z (5/2) 3 0 1 0 1 (27/2) 0 10 0) : g < m/4 := by
  have az := from_threshold t.first .p10 (by linarith only [h.al])
  have bw := t.second.early (by linarith only [h.bl,t.second.small,t.second.ordered])
  have rate := t.rest .s2 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dhi,h.xlo,t.endZ,(t.shortX w.1).2,h.al,az,bw,rate.1]

end Frankl.WeightedGap
