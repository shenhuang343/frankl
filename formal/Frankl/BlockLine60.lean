module

public import Frankl.BlockOrigin

/-!
# The score at 13/5
-/

@[expose] public section
namespace Frankl.SmallBlocks
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {N p R x h y a z b T d G : ℝ}

set_option maxHeartbeats 650000 in
lemma row60_0 (u : Origin N p R x) (s : Chain N x h y a z b T d G)
    (v : (9/40)*N ≤ y) :
    Line N p R b T d G (13/5) (29/125) := by
  by_contra bad
  have x0 : (0:ℝ)*N ≤ x := by linarith only [s.nx]
  have lo : (9/40)*N ≤ h := v.trans s.upper
  have ad0 := s.firstCut.all60
  have step0 := s.deliver (w:=(9/40)) (i:=(11/100)) (j:=0) x0 lo v
    (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have ab0 : ((13/5)-1)*b-T ≤ (51/2000)*(2*N) := by
    linarith only [s.lastCut.cond60 step0.1]
  have x1 : (129/1000)*N ≤ x :=
    minimum_x u s.pos bad ab0 ad0 (by norm_num) (by norm_num) (by norm_num)
  have step1 := s.deliver (w:=(9/40)) (i:=(1/8)) (j:=(17/100)) x1 lo v
    (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have ab1 : ((13/5)-1)*b-T ≤ (17/2000)*(2*N) := by
    linarith only [s.lastCut.B60w step1.1 step1.2]
  have x2 : (97/500)*N ≤ x :=
    base_x u s.pos bad ab1 ad0 (by norm_num) (by norm_num)
  have step2 := s.deliver (w:=(9/40)) (i:=(13/100)) (j:=0) x2 lo v
    (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have ab2 : ((13/5)-1)*b-T ≤ (17/2500)*(2*N) := by
    linarith only [s.lastCut.B60s step2.1]
  apply bad
  exact resolve u s.pos ab2 ad0 (by norm_num) (by norm_num)

set_option maxHeartbeats 650000 in
lemma row60_1 (u : Origin N p R x) (s : Chain N x h y a z b T d G)
    (hi : h ≤ (6/25)*N) :
    Line N p R b T d G (13/5) (29/125) := by
  have ad0 := s.firstCut.D60q hi
  have ab0 : ((13/5)-1)*b-T ≤ (921/25000)*(2*N) := by
    linarith only [s.lastCut.plain60]
  exact resolve u s.pos ab0 ad0 (by norm_num) (by norm_num)

set_option maxHeartbeats 650000 in
lemma row60_2 (u : Origin N p R x) (s : Chain N x h y a z b T d G)
    (lo : (6/25)*N ≤ h) (hi : h ≤ (3/10)*N) (w : y ≤ (9/40)*N) :
    Line N p R b T d G (13/5) (29/125) := by
  by_contra bad
  have v : (0:ℝ)*N ≤ y := by linarith only [s.link.one (show (0:ℝ)*N ≤ x by linarith only [s.nx])]
  have ad0 := s.firstCut.D60s hi w
  have ab0 : ((13/5)-1)*b-T ≤ (921/25000)*(2*N) := by
    linarith only [s.lastCut.plain60]
  have x1 : (97/500)*N ≤ x :=
    base_x u s.pos bad ab0 ad0 (by norm_num) (by norm_num)
  have step1 := s.deliver (w:=(291/6250)) (i:=(7/200)) (j:=(2/25)) x1 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab1 : ((13/5)-1)*b-T ≤ (33/1000)*(2*N) := by
    linarith only [s.lastCut.B60l step1.1 step1.2]
  apply bad
  exact resolve u s.pos ab1 ad0 (by norm_num) (by norm_num)

set_option maxHeartbeats 650000 in
lemma row60_3 (u : Origin N p R x) (s : Chain N x h y a z b T d G)
    (lo : (3/10)*N ≤ h) (w : y ≤ (11/100)*N) :
    Line N p R b T d G (13/5) (29/125) := by
  by_contra bad
  have v : (0:ℝ)*N ≤ y := by linarith only [s.link.one (show (0:ℝ)*N ≤ x by linarith only [s.nx])]
  have ad0 := s.firstCut.D60v w
  have ab0 : ((13/5)-1)*b-T ≤ (921/25000)*(2*N) := by
    linarith only [s.lastCut.plain60]
  have x1 : (157/1000)*N ≤ x :=
    minimum_x u s.pos bad ab0 ad0 (by norm_num) (by norm_num) (by norm_num)
  have step1 := s.deliver (w:=(471/10000)) (i:=(7/200)) (j:=(2/25)) x1 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab1 : ((13/5)-1)*b-T ≤ (33/1000)*(2*N) := by
    linarith only [s.lastCut.B60l step1.1 step1.2]
  have x2 : (9/50)*N ≤ x :=
    base_x u s.pos bad ab1 ad0 (by norm_num) (by norm_num)
  have step2 := s.deliver (w:=(27/500)) (i:=(13/250)) (j:=0) x2 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab2 : ((13/5)-1)*b-T ≤ (3/100)*(2*N) := by
    linarith only [s.lastCut.B60q step2.1]
  apply bad
  exact resolve u s.pos ab2 ad0 (by norm_num) (by norm_num)

set_option maxHeartbeats 650000 in
lemma row60_4 (u : Origin N p R x) (s : Chain N x h y a z b T d G)
    (lo : (3/10)*N ≤ h) (v : (11/100)*N ≤ y) (w : y ≤ (9/40)*N) :
    Line N p R b T d G (13/5) (29/125) := by
  by_contra bad
  have x0 : (0:ℝ)*N ≤ x := by linarith only [s.nx]
  have ad0 := s.firstCut.D60y w
  have step0 := s.deliver (w:=(11/100)) (i:=(13/250)) (j:=0) x0 lo v
    (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have ab0 : ((13/5)-1)*b-T ≤ (3/100)*(2*N) := by
    linarith only [s.lastCut.B60q step0.1]
  have x1 : (173/1000)*N ≤ x :=
    base_x u s.pos bad ab0 ad0 (by norm_num) (by norm_num)
  have step1 := s.deliver (w:=(11/100)) (i:=(39/500)) (j:=(27/200)) x1 lo v
    (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have ab1 : ((13/5)-1)*b-T ≤ (13/500)*(2*N) := by
    linarith only [s.lastCut.B60n step1.1 step1.2]
  apply bad
  exact resolve u s.pos ab1 ad0 (by norm_num) (by norm_num)

theorem batch60 (u : Origin N p R x) (s : Chain N x h y a z b T d G) :
    Line N p R b T d G (13/5) (29/125) := by
  rcases le_total ((9/40)*N) y with v|w
  · exact row60_0 u s v
  rcases le_total h ((6/25)*N) with e|l1
  · exact row60_1 u s e
  rcases le_total h ((3/10)*N) with e|l2
  · exact row60_2 u s l1 e w
  rcases le_total y ((11/100)*N) with t|t
  · exact row60_3 u s l2 t
  exact row60_4 u s l2 t w

end Frankl.SmallBlocks
