module

public import Frankl.TraceCases02

/-!
# The linear comparisons in scale interval 2, part 1
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

variable {m N x y z a b c g : ℝ}

set_option maxHeartbeats 600000

lemma region35 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 2 (5/2) 0 1 0 (9/20) 4 0 8 (21/2)) : g < m/4 := by
  have bp9 := slab27 t.second h.bl (h.bu.resolve_left (by norm_num))
  have rate := t.rest .s1 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dlo,h.yhi,t.longY (w.trans t.first.ordered),(h.bu.resolve_left (by norm_num)),bp9,rate.1]

lemma region36 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 2 (5/2) 0 1 (9/20) 1 4 0 8 (21/2)) : g < m/4 := by
  have bp7 := slab26 t.second h.bl (h.bu.resolve_left (by norm_num))
  have lineB := t.two (w.trans t.first.ordered) line4 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  have rate := t.rest .s1 (by linarith only [t.pos,h.dlo])
  have weighted3 := rate.2.2 chart35 h.ylo h.yhi
  linarith only [t.pos,h.dlo,t.longY (w.trans t.first.ordered),(h.bu.resolve_left (by norm_num)),bp7,lineB,weighted3]

lemma region37 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 2 (5/2) 0 (11/20) 0 (3/10) 4 0 (21/2) 0) : g < m/4 := by
  have bw := t.second.early (by linarith only [h.bl,t.second.small,t.second.ordered])
  have rate := t.rest .s1 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dhi,h.yhi,t.longY (w.trans t.first.ordered),h.bl,bw,rate.1]

lemma region38 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 2 (5/2) 0 (11/20) (3/10) (3/4) 4 6 (21/2) 0) : g < m/4 := by
  have lineB := t.two (w.trans t.first.ordered) line4 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  linarith only [t.pos,h.dlo,t.second.ordered,(h.au.resolve_left (by norm_num)),lineB]

lemma region39 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 2 (5/2) 0 (1/4) (3/10) (3/4) 6 16 (21/2) 0) : g < m/4 := by
  have ap8 := slab13 t.first h.al (h.au.resolve_left (by norm_num))
  have ap9 := slab14 t.first h.al (h.au.resolve_left (by norm_num))
  have bw := t.second.early (by linarith only [h.bl,t.second.small,t.second.ordered])
  have rate := t.rest .s1 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.xhi,t.longX w,t.longY (w.trans t.first.ordered),ap8,ap9,h.bl,bw,rate.1]

lemma region40 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 2 (5/2) (1/4) (11/20) (3/10) (3/4) 6 (13/2) (21/2) 0) : g < m/4 := by
  have ap5 := slab8 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p5 (by linarith only [h.bl])
  have lineB := t.two (w.trans t.first.ordered) line4 (by linarith only [t.pos,h.dlo])
    (by linarith only [t.pos,h.dhi])
  have rate := t.rest .s1 (by linarith only [t.pos,h.dlo])
  have weighted4 := rate.2.1 chart6 h.xlo h.xhi
  have weighted5 := rate.2.1 chart7 h.xlo h.xhi
  linarith only [t.pos,h.dlo,t.longX w,(h.au.resolve_left (by norm_num)),ap5,bz,lineB,weighted4,weighted5]

lemma region41 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 2 (5/2) (1/4) (7/20) (3/10) (3/4) (13/2) 8 (21/2) (25/2)) : g < m/4 := by
  have ap6 := slab16 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p5 (by linarith only [h.bl])
  have bp7 := slab42 t.second h.bl (h.bu.resolve_left (by norm_num))
  have rate := t.rest .s1 (by linarith only [t.pos,h.dlo])
  have weighted4 := rate.2.1 chart1 h.xlo h.xhi
  linarith only [t.pos,h.dlo,h.xhi,t.longX w,ap6,bz,bp7,rate.1,weighted4]

lemma region42 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 2 (5/2) (7/20) (11/20) (3/10) (3/4) (13/2) 8 (21/2) (25/2)) : g < m/4 := by
  have ap5 := slab15 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p5 (by linarith only [h.bl])
  have bp8 := slab43 t.second h.bl (h.bu.resolve_left (by norm_num))
  have rate := t.rest .s1 (by linarith only [t.pos,h.dlo])
  have weighted4 := rate.2.1 chart18 h.xlo h.xhi
  linarith only [t.pos,h.dlo,t.longX w,t.longY (w.trans t.first.ordered),ap5,(h.bu.resolve_left (by norm_num)),bz,bp8,weighted4]

lemma region43 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 2 (5/2) (1/4) (11/20) (3/10) (3/4) 8 16 (21/2) (25/2)) : g < m/4 := by
  have az := from_threshold t.first .p1 (by linarith only [h.al])
  have ap5 := slab31 t.first h.al (h.au.resolve_left (by norm_num))
  have bp8 := slab43 t.second h.bl (h.bu.resolve_left (by norm_num))
  have rate := t.rest .s1 (by linarith only [t.pos,h.dlo])
  have weighted4 := rate.2.1 chart6 h.xlo h.xhi
  linarith only [t.pos,t.longX w,h.al,az,ap5,(h.bu.resolve_left (by norm_num)),bp8,rate.1,weighted4]

lemma region44 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 2 (5/2) (1/4) (7/20) (3/10) (3/4) (13/2) (17/2) (25/2) 0) : g < m/4 := by
  have ap6 := slab18 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p9 (by linarith only [h.bl])
  have rate := t.rest .s1 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dlo,h.xhi,t.longX w,(h.au.resolve_left (by norm_num)),ap6,h.bl,bz,rate.1]

lemma region45 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 2 (5/2) (7/20) (11/20) (3/10) (3/4) (13/2) (17/2) (25/2) 0) : g < m/4 := by
  have ap5 := slab17 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p9 (by linarith only [h.bl])
  have rate := t.rest .s1 (by linarith only [t.pos,h.dlo])
  have weighted3 := rate.2.1 chart18 h.xlo h.xhi
  have weighted4 := rate.2.1 chart19 h.xlo h.xhi
  linarith only [t.pos,t.longX w,t.longY (w.trans t.first.ordered),(h.au.resolve_left (by norm_num)),ap5,bz,rate.1,weighted3,weighted4]

lemma region46 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 2 (5/2) (1/4) (11/20) (3/10) (3/4) (17/2) 16 (25/2) (27/2)) : g < m/4 := by
  have az := from_threshold t.first .p2 (by linarith only [h.al])
  have ap5 := slab33 t.first h.al (h.au.resolve_left (by norm_num))
  have bp9 := slab50 t.second h.bl (h.bu.resolve_left (by norm_num))
  have rate := t.rest .s1 (by linarith only [t.pos,h.dlo])
  have weighted4 := rate.2.1 chart6 h.xlo h.xhi
  linarith only [t.pos,t.longX w,h.al,az,ap5,(h.bu.resolve_left (by norm_num)),bp9,rate.1,weighted4]

lemma region47 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 2 (5/2) (1/4) (2/5) (3/10) (3/4) (17/2) 16 (27/2) 0) : g < m/4 := by
  have az := from_threshold t.first .p2 (by linarith only [h.al])
  have ap6 := slab34 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p10 (by linarith only [h.bl])
  have rate := t.rest .s1 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dhi,h.xhi,t.longX w,az,ap6,h.bl,bz,rate.1]

lemma region48 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 2 (5/2) (2/5) (9/20) (3/10) (3/4) (17/2) 16 (27/2) 0) : g < m/4 := by
  have az := from_threshold t.first .p2 (by linarith only [h.al])
  have ap6 := slab34 t.first h.al (h.au.resolve_left (by norm_num))
  have bz := from_threshold t.second .p10 (by linarith only [h.bl])
  have rate := t.rest .s1 (by linarith only [t.pos,h.dlo])
  have weighted4 := rate.2.1 chart25 h.xlo h.xhi
  have weighted5 := rate.2.1 chart26 h.xlo h.xhi
  linarith only [t.pos,h.dhi,t.longX w,az,ap6,bz,rate.1,weighted4,weighted5]

lemma region49 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 2 (5/2) (9/20) (11/20) (3/10) (3/4) (17/2) 16 (27/2) 0) : g < m/4 := by
  have az := from_threshold t.first .p2 (by linarith only [h.al])
  have bz := from_threshold t.second .p10 (by linarith only [h.bl])
  have rate := t.rest .s1 (by linarith only [t.pos,h.dlo])
  have weighted3 := rate.2.1 chart33 h.xlo h.xhi
  have weighted4 := rate.2.1 chart34 h.xlo h.xhi
  linarith only [t.pos,h.dhi,h.xlo,t.longX w,az,bz,rate.1,weighted3,weighted4]

lemma region50 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (h : Region m N x y z 2 (5/2) 0 (11/20) (3/10) (3/4) 16 0 (21/2) 0) : g < m/4 := by
  have az := t.first.late h.al
  have bw := t.second.early (by linarith only [h.bl,t.second.small,t.second.ordered])
  have rate := t.rest .s1 (by linarith only [t.pos,h.dlo])
  linarith only [t.pos,h.dhi,t.first.ordered,t.longX w,h.al,az,h.bl,bw,rate.1]

end Frankl.WeightedGap
