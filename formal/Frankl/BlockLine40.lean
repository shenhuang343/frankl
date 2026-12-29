module

public import Frankl.BlockOrigin

/-!
# The score at 12/5
-/

@[expose] public section
namespace Frankl.SmallBlocks
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {N p R x h y a z b T d G : ℝ}

set_option maxHeartbeats 650000 in
lemma row40_1 (u : Origin N p R x) (s : Chain N x h y a z b T d G)
    (hi : h ≤ (6/25)*N) :
    Line N p R b T d G (12/5) (79/500) := by
  have ad0 := s.firstCut.D40r hi
  have ab0 : ((12/5)-1)*b-T ≤ (69/2500)*(2*N) := by
    linarith only [s.lastCut.plain40]
  exact resolve u s.pos ab0 ad0 (by norm_num) (by norm_num)

set_option maxHeartbeats 650000 in
lemma row40_2 (u : Origin N p R x) (s : Chain N x h y a z b T d G)
    (lo : (6/25)*N ≤ h) (hi : h ≤ (11/40)*N) (w : y ≤ (11/50)*N) :
    Line N p R b T d G (12/5) (79/500) := by
  by_contra bad
  have v : (0:ℝ)*N ≤ y := by linarith only [s.link.one (show (0:ℝ)*N ≤ x by linarith only [s.nx])]
  have ad0 := s.firstCut.D40t hi w
  have ab0 : ((12/5)-1)*b-T ≤ (69/2500)*(2*N) := by
    linarith only [s.lastCut.plain40]
  have x1 : (97/500)*N ≤ x :=
    base_x u s.pos bad ab0 ad0 (by norm_num) (by norm_num)
  have step1 := s.deliver (w:=(291/6250)) (i:=(39/1000)) (j:=(2/25)) x1 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab1 : ((12/5)-1)*b-T ≤ (19/1000)*(2*N) := by
    linarith only [s.lastCut.B40t step1.1 step1.2]
  apply bad
  exact resolve u s.pos ab1 ad0 (by norm_num) (by norm_num)

set_option maxHeartbeats 650000 in
lemma row40_3 (u : Origin N p R x) (s : Chain N x h y a z b T d G)
    (lo : (11/40)*N ≤ h) (hi : h ≤ (3/10)*N) (w : y ≤ (11/50)*N) :
    Line N p R b T d G (12/5) (79/500) := by
  by_contra bad
  have v : (0:ℝ)*N ≤ y := by linarith only [s.link.one (show (0:ℝ)*N ≤ x by linarith only [s.nx])]
  have ad0 := s.firstCut.D40s hi w
  have ab0 : ((12/5)-1)*b-T ≤ (69/2500)*(2*N) := by
    linarith only [s.lastCut.plain40]
  have x1 : (19/125)*N ≤ x :=
    minimum_x u s.pos bad ab0 ad0 (by norm_num) (by norm_num) (by norm_num)
  have step1 := s.deliver (w:=(209/5000)) (i:=(39/1000)) (j:=(2/25)) x1 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab1 : ((12/5)-1)*b-T ≤ (19/1000)*(2*N) := by
    linarith only [s.lastCut.B40t step1.1 step1.2]
  apply bad
  exact resolve u s.pos ab1 ad0 (by norm_num) (by norm_num)

set_option maxHeartbeats 650000 in
lemma row40_4 (u : Origin N p R x) (s : Chain N x h y a z b T d G)
    (lo : (3/10)*N ≤ h) (hi : h ≤ (8/25)*N) (w : y ≤ (11/50)*N) :
    Line N p R b T d G (12/5) (79/500) := by
  by_contra bad
  have v : (0:ℝ)*N ≤ y := by linarith only [s.link.one (show (0:ℝ)*N ≤ x by linarith only [s.nx])]
  have ad0 := s.firstCut.D40v hi w
  have ab0 : ((12/5)-1)*b-T ≤ (69/2500)*(2*N) := by
    linarith only [s.lastCut.plain40]
  have x1 : (67/500)*N ≤ x :=
    minimum_x u s.pos bad ab0 ad0 (by norm_num) (by norm_num) (by norm_num)
  have step1 := s.deliver (w:=(201/5000)) (i:=(39/1000)) (j:=(2/25)) x1 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab1 : ((12/5)-1)*b-T ≤ (19/1000)*(2*N) := by
    linarith only [s.lastCut.B40t step1.1 step1.2]
  have x2 : (81/500)*N ≤ x :=
    base_x u s.pos bad ab1 ad0 (by norm_num) (by norm_num)
  have step2 := s.deliver (w:=(243/5000)) (i:=(6/125)) (j:=(1/10)) x2 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab2 : ((12/5)-1)*b-T ≤ (79/5000)*(2*N) := by
    linarith only [s.lastCut.B40q step2.1 step2.2]
  have x3 : (97/500)*N ≤ x :=
    base_x u s.pos bad ab2 ad0 (by norm_num) (by norm_num)
  have step3 := s.deliver (w:=(291/5000)) (i:=(11/200)) (j:=(11/100)) x3 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab3 : ((12/5)-1)*b-T ≤ (119/10000)*(2*N) := by
    linarith only [s.lastCut.B40r step3.1 step3.2]
  apply bad
  exact resolve u s.pos ab3 ad0 (by norm_num) (by norm_num)

set_option maxHeartbeats 650000 in
lemma row40_5 (u : Origin N p R x) (s : Chain N x h y a z b T d G)
    (lo : (8/25)*N ≤ h) (w : y ≤ (3/50)*N) :
    Line N p R b T d G (12/5) (79/500) := by
  by_contra bad
  have v : (0:ℝ)*N ≤ y := by linarith only [s.link.one (show (0:ℝ)*N ≤ x by linarith only [s.nx])]
  have ad0 := s.firstCut.D40b w
  have ab0 : ((12/5)-1)*b-T ≤ (69/2500)*(2*N) := by
    linarith only [s.lastCut.plain40]
  have x1 : (33/250)*N ≤ x :=
    minimum_x u s.pos bad ab0 ad0 (by norm_num) (by norm_num) (by norm_num)
  have step1 := s.deliver (w:=(132/3125)) (i:=(39/1000)) (j:=(2/25)) x1 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab1 : ((12/5)-1)*b-T ≤ (19/1000)*(2*N) := by
    linarith only [s.lastCut.B40t step1.1 step1.2]
  have x2 : (157/1000)*N ≤ x :=
    minimum_x u s.pos bad ab1 ad0 (by norm_num) (by norm_num) (by norm_num)
  have step2 := s.deliver (w:=(157/3125)) (i:=(6/125)) (j:=(1/10)) x2 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab2 : ((12/5)-1)*b-T ≤ (79/5000)*(2*N) := by
    linarith only [s.lastCut.B40q step2.1 step2.2]
  have x3 : (187/1000)*N ≤ x :=
    base_x u s.pos bad ab2 ad0 (by norm_num) (by norm_num)
  have step3 := s.deliver (w:=(187/3125)) (i:=(11/200)) (j:=(11/100)) x3 lo v
    (by norm_num) (Or.inr (by norm_num)) (by norm_num) (by norm_num)
  have ab3 : ((12/5)-1)*b-T ≤ (119/10000)*(2*N) := by
    linarith only [s.lastCut.B40r step3.1 step3.2]
  apply bad
  exact resolve u s.pos ab3 ad0 (by norm_num) (by norm_num)

set_option maxHeartbeats 650000 in
lemma row40_6 (u : Origin N p R x) (s : Chain N x h y a z b T d G)
    (lo : (8/25)*N ≤ h) (v : (3/50)*N ≤ y) (w : y ≤ (11/50)*N) :
    Line N p R b T d G (12/5) (79/500) := by
  by_contra bad
  have ad0 := s.firstCut.D40y w
  have ab0 : ((12/5)-1)*b-T ≤ (69/2500)*(2*N) := by
    linarith only [s.lastCut.plain40]
  have x1 : (1/8)*N ≤ x :=
    minimum_x u s.pos bad ab0 ad0 (by norm_num) (by norm_num) (by norm_num)
  have step1 := s.deliver (w:=(3/50)) (i:=(39/1000)) (j:=(2/25)) x1 lo v
    (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have ab1 : ((12/5)-1)*b-T ≤ (19/1000)*(2*N) := by
    linarith only [s.lastCut.B40t step1.1 step1.2]
  have x2 : (3/20)*N ≤ x :=
    minimum_x u s.pos bad ab1 ad0 (by norm_num) (by norm_num) (by norm_num)
  have step2 := s.deliver (w:=(3/50)) (i:=(6/125)) (j:=(1/10)) x2 lo v
    (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have ab2 : ((12/5)-1)*b-T ≤ (79/5000)*(2*N) := by
    linarith only [s.lastCut.B40q step2.1 step2.2]
  have x3 : (81/500)*N ≤ x :=
    base_x u s.pos bad ab2 ad0 (by norm_num) (by norm_num)
  have step3 := s.deliver (w:=(3/50)) (i:=(11/200)) (j:=(11/100)) x3 lo v
    (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have ab3 : ((12/5)-1)*b-T ≤ (119/10000)*(2*N) := by
    linarith only [s.lastCut.B40r step3.1 step3.2]
  apply bad
  exact resolve u s.pos ab3 ad0 (by norm_num) (by norm_num)

theorem switch40 (u : Origin N p R x) (s : Chain N x h y a z b T d G) :
    7/5*b-T ≤ 0 ∨ Line N p R b T d G (12/5) (79/500) := by
  rcases le_total ((11/50)*N) y with v|w
  · have lo : 11/50*N ≤ h := v.trans s.upper
    have x0 : (0:ℝ)*N ≤ x := by linarith only [s.nx]
    have e := s.deliver (w:=11/50) (i:=11/100) (j:=0) x0 lo v
      (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
    exact Or.inl (by simpa using s.lastCut.B40n e.1)
  right
  rcases le_total h ((6/25)*N) with e|l1
  · exact row40_1 u s e
  rcases le_total h ((11/40)*N) with e|l2
  · exact row40_2 u s l1 e w
  rcases le_total h ((3/10)*N) with e|l3
  · exact row40_3 u s l2 e w
  rcases le_total h ((8/25)*N) with e|l4
  · exact row40_4 u s l3 e w
  rcases le_total y ((3/50)*N) with t|t
  · exact row40_5 u s l4 t
  exact row40_6 u s l4 t w

theorem batch40 (u : Origin N p R x) (s : Chain N x h y a z b T d G) :
    Line N p R b T d G (12/5) (19/120) := by
  rcases switch40 u s with e|e
  · exact resolve u s.pos (B:=0) (by linarith only [e]) s.firstCut.all40
      (by norm_num) (by norm_num)
  unfold Line at e ⊢
  linarith only [e,s.pos]

end Frankl.SmallBlocks
