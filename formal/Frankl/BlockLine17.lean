module

public import Frankl.BlockOrigin

/-!
# The score at 217/100
-/

@[expose] public section
namespace Frankl.SmallBlocks
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {N p R x h y a z b T d G : ℝ}

set_option maxHeartbeats 650000 in
lemma row17_0 (u : Origin N p R x) (s : Chain N x h y a z b T d G)
    (hi : h ≤ (1/5)*N) :
    Line N p R b T d G (217/100) (73/800) := by
  have ad0 := s.firstCut.D17t hi
  have ab0 : ((217/100)-1)*b-T ≤ (99/5000)*(2*N) := by
    linarith only [s.lastCut.B17a]
  exact resolve u s.pos ab0 ad0 (by norm_num) (by norm_num)

set_option maxHeartbeats 650000 in
lemma row17_1 (u : Origin N p R x) (s : Chain N x h y a z b T d G)
    (lo : (1/5)*N ≤ h) (hi : h ≤ (23/100)*N) :
    Line N p R b T d G (217/100) (73/800) := by
  by_contra bad
  have v : (0:ℝ)*N ≤ y := by linarith only [s.link.one (show (0:ℝ)*N ≤ x by linarith only [s.nx])]
  have ad0 := s.firstCut.D17v hi
  have ab0 : ((217/100)-1)*b-T ≤ (99/5000)*(2*N) := by
    linarith only [s.lastCut.B17a]
  have x1 : (31/200)*N ≤ x :=
    minimum_x u s.pos bad ab0 ad0 (by norm_num) (by norm_num) (by norm_num)
  have step1 := s.deliver (w:=(31/1000)) (i:=(3/100)) (j:=(13/200)) x1 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab1 : ((217/100)-1)*b-T ≤ (13/1000)*(2*N) := by
    linarith only [s.lastCut.B17t step1.1 step1.2]
  apply bad
  exact resolve u s.pos ab1 ad0 (by norm_num) (by norm_num)

set_option maxHeartbeats 650000 in
lemma row17_2 (u : Origin N p R x) (s : Chain N x h y a z b T d G)
    (lo : (23/100)*N ≤ h) (hi : h ≤ (1/4)*N) :
    Line N p R b T d G (217/100) (73/800) := by
  by_contra bad
  have v : (0:ℝ)*N ≤ y := by linarith only [s.link.one (show (0:ℝ)*N ≤ x by linarith only [s.nx])]
  have ad0 := s.firstCut.D17r hi
  have ab0 : ((217/100)-1)*b-T ≤ (99/5000)*(2*N) := by
    linarith only [s.lastCut.B17a]
  have x1 : (129/1000)*N ≤ x :=
    minimum_x u s.pos bad ab0 ad0 (by norm_num) (by norm_num) (by norm_num)
  have step1 := s.deliver (w:=(2967/100000)) (i:=(1/40)) (j:=(23/400)) x1 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab1 : ((217/100)-1)*b-T ≤ (33/2000)*(2*N) := by
    linarith only [s.lastCut.B17b step1.1 step1.2]
  have x2 : (7/50)*N ≤ x :=
    minimum_x u s.pos bad ab1 ad0 (by norm_num) (by norm_num) (by norm_num)
  have step2 := s.deliver (w:=(161/5000)) (i:=(3/100)) (j:=(13/200)) x2 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab2 : ((217/100)-1)*b-T ≤ (13/1000)*(2*N) := by
    linarith only [s.lastCut.B17t step2.1 step2.2]
  have x3 : (19/125)*N ≤ x :=
    minimum_x u s.pos bad ab2 ad0 (by norm_num) (by norm_num) (by norm_num)
  have step3 := s.deliver (w:=(437/12500)) (i:=(33/1000)) (j:=(7/100)) x3 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab3 : ((217/100)-1)*b-T ≤ (23/2000)*(2*N) := by
    linarith only [s.lastCut.B17c step3.1 step3.2]
  have x4 : (157/1000)*N ≤ x :=
    minimum_x u s.pos bad ab3 ad0 (by norm_num) (by norm_num) (by norm_num)
  have step4 := s.deliver (w:=(3611/100000)) (i:=(9/250)) (j:=(3/40)) x4 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab4 : ((217/100)-1)*b-T ≤ (39/5000)*(2*N) := by
    linarith only [s.lastCut.B17q step4.1 step4.2]
  apply bad
  exact resolve u s.pos ab4 ad0 (by norm_num) (by norm_num)

set_option maxHeartbeats 650000 in
lemma row17_3 (u : Origin N p R x) (s : Chain N x h y a z b T d G)
    (lo : (1/4)*N ≤ h) (hi : h ≤ (3/10)*N) :
    Line N p R b T d G (217/100) (73/800) := by
  by_contra bad
  have v : (0:ℝ)*N ≤ y := by linarith only [s.link.one (show (0:ℝ)*N ≤ x by linarith only [s.nx])]
  have ad0 := s.firstCut.D17s hi
  have ab0 : ((217/100)-1)*b-T ≤ (99/5000)*(2*N) := by
    linarith only [s.lastCut.B17a]
  have x1 : (117/1000)*N ≤ x :=
    minimum_x u s.pos bad ab0 ad0 (by norm_num) (by norm_num) (by norm_num)
  have step1 := s.deliver (w:=(117/4000)) (i:=(1/40)) (j:=(23/400)) x1 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab1 : ((217/100)-1)*b-T ≤ (33/2000)*(2*N) := by
    linarith only [s.lastCut.B17b step1.1 step1.2]
  have x2 : (16/125)*N ≤ x :=
    minimum_x u s.pos bad ab1 ad0 (by norm_num) (by norm_num) (by norm_num)
  have step2 := s.deliver (w:=(4/125)) (i:=(3/100)) (j:=(13/200)) x2 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab2 : ((217/100)-1)*b-T ≤ (13/1000)*(2*N) := by
    linarith only [s.lastCut.B17t step2.1 step2.2]
  have x3 : (7/50)*N ≤ x :=
    minimum_x u s.pos bad ab2 ad0 (by norm_num) (by norm_num) (by norm_num)
  have step3 := s.deliver (w:=(7/200)) (i:=(33/1000)) (j:=(7/100)) x3 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab3 : ((217/100)-1)*b-T ≤ (23/2000)*(2*N) := by
    linarith only [s.lastCut.B17c step3.1 step3.2]
  have x4 : (73/500)*N ≤ x :=
    minimum_x u s.pos bad ab3 ad0 (by norm_num) (by norm_num) (by norm_num)
  have step4 := s.deliver (w:=(73/2000)) (i:=(9/250)) (j:=(3/40)) x4 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab4 : ((217/100)-1)*b-T ≤ (39/5000)*(2*N) := by
    linarith only [s.lastCut.B17q step4.1 step4.2]
  have x5 : (4/25)*N ≤ x :=
    base_x u s.pos bad ab4 ad0 (by norm_num) (by norm_num)
  have step5 := s.deliver (w:=(1/25)) (i:=(1/25)) (j:=(17/200)) x5 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab5 : ((217/100)-1)*b-T ≤ (1/200)*(2*N) := by
    linarith only [s.lastCut.B17d step5.1 step5.2]
  apply bad
  exact resolve u s.pos ab5 ad0 (by norm_num) (by norm_num)

set_option maxHeartbeats 650000 in
lemma row17_4 (u : Origin N p R x) (s : Chain N x h y a z b T d G)
    (lo : (3/10)*N ≤ h) :
    Line N p R b T d G (217/100) (73/800) := by
  by_contra bad
  have v : (0:ℝ)*N ≤ y := by linarith only [s.link.one (show (0:ℝ)*N ≤ x by linarith only [s.nx])]
  have ad0 := s.firstCut.all17
  have ab0 : ((217/100)-1)*b-T ≤ (99/5000)*(2*N) := by
    linarith only [s.lastCut.B17a]
  have x1 : (91/1000)*N ≤ x :=
    minimum_x u s.pos bad ab0 ad0 (by norm_num) (by norm_num) (by norm_num)
  have step1 := s.deliver (w:=(273/10000)) (i:=(1/40)) (j:=(23/400)) x1 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab1 : ((217/100)-1)*b-T ≤ (33/2000)*(2*N) := by
    linarith only [s.lastCut.B17b step1.1 step1.2]
  have x2 : (103/1000)*N ≤ x :=
    minimum_x u s.pos bad ab1 ad0 (by norm_num) (by norm_num) (by norm_num)
  have step2 := s.deliver (w:=(309/10000)) (i:=(3/100)) (j:=(13/200)) x2 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab2 : ((217/100)-1)*b-T ≤ (13/1000)*(2*N) := by
    linarith only [s.lastCut.B17t step2.1 step2.2]
  have x3 : (23/200)*N ≤ x :=
    minimum_x u s.pos bad ab2 ad0 (by norm_num) (by norm_num) (by norm_num)
  have step3 := s.deliver (w:=(69/2000)) (i:=(33/1000)) (j:=(7/100)) x3 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab3 : ((217/100)-1)*b-T ≤ (23/2000)*(2*N) := by
    linarith only [s.lastCut.B17c step3.1 step3.2]
  have x4 : (3/25)*N ≤ x :=
    minimum_x u s.pos bad ab3 ad0 (by norm_num) (by norm_num) (by norm_num)
  have ad4 := s.firstCut.cond17 (by linarith only [x4,s.pos])
  have step4 := s.deliver (w:=(9/250)) (i:=(9/250)) (j:=(3/40)) x4 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab4 : ((217/100)-1)*b-T ≤ (39/5000)*(2*N) := by
    linarith only [s.lastCut.B17q step4.1 step4.2]
  have x5 : (137/1000)*N ≤ x :=
    minimum_x u s.pos bad ab4 ad4 (by norm_num) (by norm_num) (by norm_num)
  have step5 := s.deliver (w:=(411/10000)) (i:=(1/25)) (j:=(17/200)) x5 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab5 : ((217/100)-1)*b-T ≤ (1/200)*(2*N) := by
    linarith only [s.lastCut.B17d step5.1 step5.2]
  have x6 : (147/1000)*N ≤ x :=
    minimum_x u s.pos bad ab5 ad4 (by norm_num) (by norm_num) (by norm_num)
  have step6 := s.deliver (w:=(441/10000)) (i:=(43/1000)) (j:=(19/200)) x6 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab6 : ((217/100)-1)*b-T ≤ (1/500)*(2*N) := by
    linarith only [s.lastCut.B17e step6.1 step6.2]
  have x7 : (157/1000)*N ≤ x :=
    minimum_x u s.pos bad ab6 ad4 (by norm_num) (by norm_num) (by norm_num)
  have step7 := s.deliver (w:=(471/10000)) (i:=(23/500)) (j:=(1/10)) x7 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab7 : ((217/100)-1)*b-T ≤ 0*(2*N) := by
    linarith only [s.lastCut.B17n step7.1 step7.2]
  apply bad
  exact resolve u s.pos ab7 ad4 (by norm_num) (by norm_num)

theorem batch17 (u : Origin N p R x) (s : Chain N x h y a z b T d G) :
    Line N p R b T d G (217/100) (73/800) := by
  rcases le_total h ((1/5)*N) with e|l0
  · exact row17_0 u s e
  rcases le_total h ((23/100)*N) with e|l1
  · exact row17_1 u s l0 e
  rcases le_total h ((1/4)*N) with e|l2
  · exact row17_2 u s l1 e
  rcases le_total h ((3/10)*N) with e|l3
  · exact row17_3 u s l2 e
  exact row17_4 u s l3

end Frankl.SmallBlocks
