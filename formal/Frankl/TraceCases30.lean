module

public import Frankl.TraceCases21

/-!
# The linear comparisons in scale interval 4, part 1
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

variable {m N x y z a b c g : ℝ}

set_option maxHeartbeats 600000

lemma region74 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 3 (7/2) 0 1 0 1 6 8 12 0) : g < m/4 := by
  have lineB := t.two (w.trans t.first.ordered) line6 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  linarith only [t.pos,h.dlo,t.second.ordered,(h.au.resolve_left (by norm_num)),lineB]

lemma region75 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 3 (7/2) 0 (7/20) 0 1 8 0 12 (27/2)) : g < m/4 := by
  have aw := t.first.early (by linarith only [h.al,t.first.small,t.first.ordered])
  have bp9 := slab48 t.second h.bl (h.bu.resolve_left (by norm_num))
  have lineB := t.two (w.trans t.first.ordered) line6 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  have rate := t.rest .s3 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dlo,h.xhi,t.longX w,aw,(h.bu.resolve_left (by norm_num)),bp9,lineB,rate.1]

lemma region76 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 3 (7/2) (7/20) 1 0 1 8 0 12 (27/2)) : g < m/4 := by
  have aw := t.first.early (by linarith only [h.al,t.first.small,t.first.ordered])
  have bp9 := slab48 t.second h.bl (h.bu.resolve_left (by norm_num))
  have lineA := t.one w line2 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  have lineB := t.two (w.trans t.first.ordered) line6 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  have rate := t.rest .s3 (by linarith only [t.pos,h.dlo])
  have weighted5 := rate.2.1 chart24 h.xlo h.xhi
  linarith only [t.pos,h.dlo,t.longX w,aw,(h.bu.resolve_left (by norm_num)),bp9,lineA,lineB,weighted5]

lemma region77 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 3 (7/2) 0 (2/5) 0 1 8 11 (27/2) 0) : g < m/4 := by
  have ap8 := slab28 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p10 (by linarith only [h.bl])
  have rate := t.rest .s3 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dlo,h.xhi,t.longX w,(h.au.resolve_left (by norm_num)),ap8,h.bl,bz,rate.1]

lemma region78 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 3 (7/2) 0 (2/5) 0 1 11 0 (27/2) 0) : g < m/4 := by
  have az := from_threshold t.first .p6 (by linarith only [h.al])
  have bz := from_threshold t.second .p10 (by linarith only [h.bl])
  have rate := t.rest .s3 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dhi,h.xhi,t.endZ,t.longX w,h.al,az,bz,rate.1]

lemma region79 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 3 (7/2) (2/5) (3/5) 0 1 8 (21/2) (27/2) 16) : g < m/4 := by
  have az := from_threshold t.first .p1 (by linarith only [h.al])
  have ap6 := slab25 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p10 (by linarith only [h.bl])
  have bp10 := slab52 t.second h.bl (h.bu.resolve_left (by norm_num))
  have lineA := t.one w line2 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  have rate := t.rest .s3 (by linarith only [t.pos,h.dlo])
  have weighted6 := rate.2.1 chart31 h.xlo h.xhi
  linarith only [t.pos,t.longX w,az,ap6,(h.bu.resolve_left (by norm_num)),bz,bp10,lineA,weighted6]

lemma region80 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 3 (7/2) (2/5) (3/5) 0 1 8 (21/2) 16 0) : g < m/4 := by
  have az := from_threshold t.first .p1 (by linarith only [h.al])
  have ap6 := slab25 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := t.second.late h.bl
  have rate := t.rest .s3 (by linarith only [t.pos,h.dlo])
  have weighted4 := rate.2.1 chart30 h.xlo h.xhi
  have weighted5 := rate.2.1 chart31 h.xlo h.xhi
  linarith only [t.pos,h.dhi,t.longX w,(h.au.resolve_left (by norm_num)),az,ap6,bz,weighted4,weighted5]

lemma region81 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 3 (7/2) (2/5) (3/5) 0 1 (21/2) 0 (27/2) 16) : g < m/4 := by
  have az := from_threshold t.first .p5 (by linarith only [h.al])
  have bp10 := slab52 t.second h.bl (h.bu.resolve_left (by norm_num))
  have rate := t.rest .s3 (by linarith only [t.pos,h.dlo])
  have weighted3 := rate.2.1 chart32 h.xlo h.xhi
  linarith only [t.pos,h.dhi,t.longX w,h.al,az,(h.bu.resolve_left (by norm_num)),bp10,rate.1,weighted3]

lemma region82 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 3 (7/2) (2/5) (3/5) 0 1 (21/2) 11 16 0) : g < m/4 := by
  have az := from_threshold t.first .p5 (by linarith only [h.al])
  have ap7 := slab41 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := t.second.late h.bl
  have rate := t.rest .s3 (by linarith only [t.pos,h.dlo])
  have weighted4 := rate.2.1 chart30 h.xlo h.xhi
  have weighted5 := rate.2.1 chart31 h.xlo h.xhi
  linarith only [t.pos,h.dhi,t.longX w,(h.au.resolve_left (by norm_num)),az,ap7,bz,weighted4,weighted5]

lemma region83 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 3 (7/2) (2/5) (3/5) 0 1 11 0 16 0) : g < m/4 := by
  have az := from_threshold t.first .p6 (by linarith only [h.al])
  have bz := t.second.late h.bl
  have rate := t.rest .s3 (by linarith only [t.pos,h.dlo])
  have weighted3 := rate.2.1 chart30 h.xlo h.xhi
  have weighted4 := rate.2.1 chart31 h.xlo h.xhi
  linarith only [t.pos,h.dhi,t.longX w,h.al,az,bz,rate.1,weighted3,weighted4]

lemma region84 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 3 (7/2) (3/5) 1 0 1 8 0 (27/2) 0) : g < m/4 := by
  have az := from_threshold t.first .p1 (by linarith only [h.al])
  have bz := from_threshold t.second .p10 (by linarith only [h.bl])
  have lineA := t.one w line2 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  have rate := t.rest .s3 (by linarith only [t.pos,h.dlo])
  have weighted4 := rate.2.1 chart41 h.xlo h.xhi
  linarith only [t.pos,h.dhi,h.xlo,t.endZ,t.longX w,az,bz,lineA,weighted4]

lemma region85 (t : Frame m N x y z a b c g) (w : x ≤ 9 ∧ 10 ≤ y)
    (h : Region m N x y z 3 (7/2) 0 1 0 1 6 (17/2) 12 0) : g < m/4 := by
  have ap12 := slab10 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p8 (by linarith only [h.bl])
  have lineB := t.two w.2 line6 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  have rate := t.rest .s3 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dlo,(t.shortX w.1).1,(t.shortX w.1).2,(h.au.resolve_left (by norm_num)),ap12,bz,lineB,rate.1]

lemma region86 (t : Frame m N x y z a b c g) (w : x ≤ 9 ∧ 10 ≤ y)
    (h : Region m N x y z 3 (7/2) 0 1 0 1 (17/2) 0 12 0) : g < m/4 := by
  have aw := t.first.early (by linarith only [h.al,t.first.small,t.first.ordered])
  have bz := from_threshold t.second .p8 (by linarith only [h.bl])
  have lineB := t.two w.2 line6 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  have rate := t.rest .s3 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dhi,h.xlo,t.endZ,(t.shortX w.1).2,aw,bz,lineB,rate.1]

lemma region87 (t : Frame m N x y z a b c g) (w : y ≤ 9)
    (h : Region m N x y z 3 (7/2) 0 1 0 1 6 0 12 0) : g < m/4 := by
  have bz := from_threshold t.second .p8 (by linarith only [h.bl])
  have rate := t.rest .s3 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.ylo,t.endZ,(t.shortY w).2,bz,rate.1]

end Frankl.WeightedGap
