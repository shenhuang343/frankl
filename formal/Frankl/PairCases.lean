module

public import Frankl.SlicePlanes

/-!
# Linear proofs for the twenty-two regions
-/

@[expose] public section
namespace Frankl.AdjacentGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


structure Triple (m N x y z a b c : ℝ) : Prop where
  pos : 0 < m
  low : 2*m ≤ N
  high : N ≤ 4*m
  start : a ≤ x/2
  middle : b ≤ y/2
  first : Change N x y a b
  second : Change (2*N) y z b c
  one : ∀ {d D u v L : ℝ}, Line d D u v L → d*m ≤ N → N ≤ D*m →
    x+L*(y-x) < u*m+v*N
  two : ∀ {d D u v L : ℝ}, Line d D u v L → d*m ≤ 2*N → 2*N ≤ D*m →
    y+L*(z-y) < u*m+v*(2*N)
  lowY : 6*y ≤ 2*N
  highY : 2*N ≤ 20*y
  lowZ : 8*z ≤ 2*(2*N)
  highZ : 2*(2*N) ≤ 24*z

structure Panel (m N y z d D l u r v : ℝ) : Prop where
  lo : d*m ≤ N
  hi : N ≤ D*m
  al : l*y ≤ 2*N
  au : 2*N ≤ u*y
  bl : r*z ≤ 2*(2*N)
  bu : 2*(2*N) ≤ v*z

variable {m N x y z a b c : ℝ}

lemma from_threshold {l u v p w : ℝ} (f : Change N x y u v)
    (s : Threshold l p w) (q : 2*l*y ≤ 2*N) :
    v-u ≤ (4-p)*(y-x) := f.step s (by linarith only [q])

lemma piece0 (t : Triple m N x y z a b c) (p : Panel m N y z 2 (5/2) 6 20 8 (21/2)) :
    c < m/3 := by
  have snd := t.two line4 (by linarith only [p.lo]) (by linarith only [p.hi])
  have bp7 := plane7 t.second p.bl p.bu
  linarith only [t.pos,p.lo,t.middle,snd,p.bu,bp7]

lemma piece1 (t : Triple m N x y z a b c) (p : Panel m N y z 2 (5/2) 6 (17/2) (21/2) 11) :
    c < m/3 := by
  have snd := t.two line4 (by linarith only [p.lo]) (by linarith only [p.hi])
  have bz := from_threshold t.second .p5 (by linarith only [p.bl])
  have bp7 := plane15 t.second p.bl p.bu
  linarith only [t.pos,t.middle,snd,p.bu,bz,bp7]

lemma piece2 (t : Triple m N x y z a b c) (p : Panel m N y z 2 (5/2) 6 (17/2) 11 (23/2)) :
    c < m/3 := by
  have snd := t.two line4 (by linarith only [p.lo]) (by linarith only [p.hi])
  have bz := from_threshold t.second .p6 (by linarith only [p.bl])
  have bp7 := plane17 t.second p.bl p.bu
  linarith only [t.pos,t.middle,snd,p.bu,bz,bp7]

lemma piece3 (t : Triple m N x y z a b c) (p : Panel m N y z 2 (5/2) 6 (17/2) (23/2) 12) :
    c < m/3 := by
  have snd := t.two line4 (by linarith only [p.lo]) (by linarith only [p.hi])
  have bz := from_threshold t.second .p7 (by linarith only [p.bl])
  have bp7 := plane18 t.second p.bl p.bu
  linarith only [t.pos,t.middle,snd,p.bu,bz,bp7]

lemma piece4 (t : Triple m N x y z a b c) (p : Panel m N y z 2 (5/2) 6 (15/2) 12 24) :
    c < m/3 := by
  have fst := t.one line0 p.lo p.hi
  have ap5 := plane0 t.first p.al p.au
  have bz := from_threshold t.second .p8 (by linarith only [p.bl])
  have bp8 := plane20 t.second p.bl p.bu
  linarith only [t.pos,t.middle,fst,p.au,t.start,ap5,bz,bp8]

lemma piece5 (t : Triple m N x y z a b c) (p : Panel m N y z 2 (5/2) (15/2) (17/2) 12 (25/2)) :
    c < m/3 := by
  have fst := t.one line0 p.lo p.hi
  have az := from_threshold t.first .p0 (by linarith only [p.al])
  have ap5 := plane5 t.first p.al p.au
  have bz := from_threshold t.second .p8 (by linarith only [p.bl])
  have bp8 := plane19 t.second p.bl p.bu
  linarith only [t.pos,fst,t.start,az,ap5,p.bu,bz,bp8]

lemma piece6 (t : Triple m N x y z a b c) (p : Panel m N y z 2 (5/2) (15/2) (17/2) (25/2) 24) :
    c < m/3 := by
  have fst := t.one line0 p.lo p.hi
  have az := from_threshold t.first .p0 (by linarith only [p.al])
  have ap5 := plane5 t.first p.al p.au
  have bz := from_threshold t.second .p9 (by linarith only [p.bl])
  have bp8 := plane23 t.second p.bl p.bu
  linarith only [t.pos,p.hi,fst,t.start,az,ap5,bz,bp8]

lemma piece7 (t : Triple m N x y z a b c) (p : Panel m N y z 2 (5/2) (17/2) 20 (21/2) 24) :
    c < m/3 := by
  have fst := t.one line0 p.lo p.hi
  have az := from_threshold t.first .p2 (by linarith only [p.al])
  have bz := from_threshold t.second .p5 (by linarith only [p.bl])
  have bp9 := plane16 t.second p.bl p.bu
  linarith only [t.pos,p.hi,fst,p.al,t.start,az,bz,bp9]

lemma piece8 (t : Triple m N x y z a b c) (p : Panel m N y z (5/2) 3 6 20 8 (25/2)) :
    c < m/3 := by
  have snd := t.two line5 (by linarith only [p.lo]) (by linarith only [p.hi])
  have bp8 := plane8 t.second p.bl p.bu
  linarith only [t.pos,p.lo,t.middle,snd,p.bu,bp8]

lemma piece9 (t : Triple m N x y z a b c) (p : Panel m N y z (5/2) 3 6 8 (25/2) (29/2)) :
    c < m/3 := by
  have fst := t.one line1 p.lo p.hi
  have ap5 := plane1 t.first p.al p.au
  have bz := from_threshold t.second .p9 (by linarith only [p.bl])
  have bp8 := plane21 t.second p.bl p.bu
  linarith only [t.pos,t.middle,fst,p.au,t.start,ap5,bz,bp8]

lemma piece10 (t : Triple m N x y z a b c) (p : Panel m N y z (5/2) 3 8 (17/2) (25/2) (29/2)) :
    c < m/3 := by
  have fst := t.one line1 p.lo p.hi
  have az := from_threshold t.first .p1 (by linarith only [p.al])
  have ap5 := plane6 t.first p.al p.au
  have bz := from_threshold t.second .p9 (by linarith only [p.bl])
  have bp9 := plane22 t.second p.bl p.bu
  linarith only [t.pos,fst,p.au,t.start,az,ap5,bz,bp9]

lemma piece11 (t : Triple m N x y z a b c) (p : Panel m N y z (5/2) 3 (17/2) 9 (25/2) (29/2)) :
    c < m/3 := by
  have fst := t.one line1 p.lo p.hi
  have az := from_threshold t.first .p2 (by linarith only [p.al])
  have ap6 := plane11 t.first p.al p.au
  have bz := from_threshold t.second .p9 (by linarith only [p.bl])
  have bp9 := plane22 t.second p.bl p.bu
  linarith only [t.pos,fst,t.start,az,ap6,p.bu,bz,bp9]

lemma piece12 (t : Triple m N x y z a b c) (p : Panel m N y z (5/2) 3 6 9 (29/2) 24) :
    c < m/3 := by
  have fst := t.one line1 p.lo p.hi
  have ap5 := plane2 t.first p.al p.au
  have bz := from_threshold t.second .p11 (by linarith only [p.bl])
  linarith only [t.pos,t.middle,fst,p.au,t.start,ap5,p.bl,bz]

lemma piece13 (t : Triple m N x y z a b c) (p : Panel m N y z (5/2) 3 9 20 (25/2) 24) :
    c < m/3 := by
  have fst := t.one line1 p.lo p.hi
  have az := from_threshold t.first .p3 (by linarith only [p.al])
  have bz := from_threshold t.second .p9 (by linarith only [p.bl])
  have bp9 := plane24 t.second p.bl p.bu
  linarith only [t.pos,p.hi,fst,p.al,t.start,az,bz,bp9]

lemma piece14 (t : Triple m N x y z a b c) (p : Panel m N y z 3 (7/2) 6 20 8 (27/2)) :
    c < m/3 := by
  have snd := t.two line6 (by linarith only [p.lo]) (by linarith only [p.hi])
  have bp9 := plane9 t.second p.bl p.bu
  linarith only [t.pos,p.lo,t.middle,snd,p.bu,bp9]

lemma piece15 (t : Triple m N x y z a b c) (p : Panel m N y z 3 (7/2) 6 9 (27/2) 24) :
    c < m/3 := by
  have fst := t.one line2 p.lo p.hi
  have ap6 := plane3 t.first p.al p.au
  have bz := from_threshold t.second .p10 (by linarith only [p.bl])
  have bp9 := plane26 t.second p.bl p.bu
  linarith only [t.pos,p.lo,fst,p.au,t.start,ap6,bz,bp9]

lemma piece16 (t : Triple m N x y z a b c) (p : Panel m N y z 3 (7/2) 9 20 (27/2) 15) :
    c < m/3 := by
  have fst := t.one line2 p.lo p.hi
  have az := from_threshold t.first .p3 (by linarith only [p.al])
  have ap6 := plane12 t.first p.al p.au
  have bz := from_threshold t.second .p10 (by linarith only [p.bl])
  have bp9 := plane25 t.second p.bl p.bu
  linarith only [t.pos,fst,t.start,az,ap6,p.bu,bz,bp9]

lemma piece17 (t : Triple m N x y z a b c) (p : Panel m N y z 3 (7/2) 9 20 15 24) :
    c < m/3 := by
  have fst := t.one line2 p.lo p.hi
  have az := from_threshold t.first .p3 (by linarith only [p.al])
  have ap6 := plane12 t.first p.al p.au
  have bz := from_threshold t.second .p12 (by linarith only [p.bl])
  have bp10 := plane29 t.second p.bl p.bu
  linarith only [t.pos,p.hi,fst,t.start,az,ap6,bz,bp10]

lemma piece18 (t : Triple m N x y z a b c) (p : Panel m N y z (7/2) 4 6 20 8 (29/2)) :
    c < m/3 := by
  have snd := t.two line7 (by linarith only [p.lo]) (by linarith only [p.hi])
  have bp10 := plane10 t.second p.bl p.bu
  linarith only [t.pos,p.lo,t.middle,snd,p.bu,bp10]

lemma piece19 (t : Triple m N x y z a b c) (p : Panel m N y z (7/2) 4 6 10 (29/2) 24) :
    c < m/3 := by
  have fst := t.one line3 p.lo p.hi
  have ap6 := plane4 t.first p.al p.au
  have bz := from_threshold t.second .p11 (by linarith only [p.bl])
  have bp10 := plane28 t.second p.bl p.bu
  linarith only [t.pos,p.lo,fst,p.au,t.start,ap6,bz,bp10]

lemma piece20 (t : Triple m N x y z a b c) (p : Panel m N y z (7/2) 4 10 20 (29/2) 16) :
    c < m/3 := by
  have fst := t.one line3 p.lo p.hi
  have az := from_threshold t.first .p4 (by linarith only [p.al])
  have ap6 := plane13 t.first p.al p.au
  have bp10 := plane27 t.second p.bl p.bu
  linarith only [t.pos,fst,p.al,t.start,az,ap6,p.bu,bp10]

lemma piece21 (t : Triple m N x y z a b c) (p : Panel m N y z (7/2) 4 10 20 16 24) :
    c < m/3 := by
  have fst := t.one line3 p.lo p.hi
  have az := from_threshold t.first .p4 (by linarith only [p.al])
  have ap7 := plane14 t.first p.al p.au
  have bz := t.second.late p.bl
  linarith only [t.pos,p.hi,fst,t.start,az,ap7,bz]

end Frankl.AdjacentGap
