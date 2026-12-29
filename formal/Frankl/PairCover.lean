module

public import Frankl.PairCases

/-!
# Coverage of the closed intervals
-/

@[expose] public section
namespace Frankl.AdjacentGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {m N x y z a b c : ℝ}

lemma row0 (t : Triple m N x y z a b c)
    (lo : 2*m ≤ N) (hi : N ≤ (5/2)*m) : c < m/3 := by
  rcases le_total (2*(2*N)) ((21/2)*z) with s0|s0
  · exact piece0 t ⟨lo,hi,t.lowY,t.highY,t.lowZ,s0⟩
  · rcases le_total (2*N) ((17/2)*y) with s1|s1
    · rcases le_total (2*(2*N)) (11*z) with s2|s2
      · exact piece1 t ⟨lo,hi,t.lowY,s1,s0,s2⟩
      · rcases le_total (2*(2*N)) ((23/2)*z) with s3|s3
        · exact piece2 t ⟨lo,hi,t.lowY,s1,s2,s3⟩
        · rcases le_total (2*(2*N)) (12*z) with s4|s4
          · exact piece3 t ⟨lo,hi,t.lowY,s1,s3,s4⟩
          · rcases le_total (2*N) ((15/2)*y) with s5|s5
            · exact piece4 t ⟨lo,hi,t.lowY,s5,s4,t.highZ⟩
            · rcases le_total (2*(2*N)) ((25/2)*z) with s6|s6
              · exact piece5 t ⟨lo,hi,s5,s1,s4,s6⟩
              · exact piece6 t ⟨lo,hi,s5,s1,s6,t.highZ⟩
    · exact piece7 t ⟨lo,hi,s1,t.highY,s0,t.highZ⟩

lemma row1 (t : Triple m N x y z a b c)
    (lo : (5/2)*m ≤ N) (hi : N ≤ 3*m) : c < m/3 := by
  rcases le_total (2*(2*N)) ((25/2)*z) with s0|s0
  · exact piece8 t ⟨lo,hi,t.lowY,t.highY,t.lowZ,s0⟩
  · rcases le_total (2*N) (9*y) with s1|s1
    · rcases le_total (2*(2*N)) ((29/2)*z) with s2|s2
      · rcases le_total (2*N) (8*y) with s3|s3
        · exact piece9 t ⟨lo,hi,t.lowY,s3,s0,s2⟩
        · rcases le_total (2*N) ((17/2)*y) with s4|s4
          · exact piece10 t ⟨lo,hi,s3,s4,s0,s2⟩
          · exact piece11 t ⟨lo,hi,s4,s1,s0,s2⟩
      · exact piece12 t ⟨lo,hi,t.lowY,s1,s2,t.highZ⟩
    · exact piece13 t ⟨lo,hi,s1,t.highY,s0,t.highZ⟩

lemma row2 (t : Triple m N x y z a b c)
    (lo : 3*m ≤ N) (hi : N ≤ (7/2)*m) : c < m/3 := by
  rcases le_total (2*(2*N)) ((27/2)*z) with s0|s0
  · exact piece14 t ⟨lo,hi,t.lowY,t.highY,t.lowZ,s0⟩
  · rcases le_total (2*N) (9*y) with s1|s1
    · exact piece15 t ⟨lo,hi,t.lowY,s1,s0,t.highZ⟩
    · rcases le_total (2*(2*N)) (15*z) with s2|s2
      · exact piece16 t ⟨lo,hi,s1,t.highY,s0,s2⟩
      · exact piece17 t ⟨lo,hi,s1,t.highY,s2,t.highZ⟩

lemma row3 (t : Triple m N x y z a b c)
    (lo : (7/2)*m ≤ N) (hi : N ≤ 4*m) : c < m/3 := by
  rcases le_total (2*(2*N)) ((29/2)*z) with s0|s0
  · exact piece18 t ⟨lo,hi,t.lowY,t.highY,t.lowZ,s0⟩
  · rcases le_total (2*N) (10*y) with s1|s1
    · exact piece19 t ⟨lo,hi,t.lowY,s1,s0,t.highZ⟩
    · rcases le_total (2*(2*N)) (16*z) with s2|s2
      · exact piece20 t ⟨lo,hi,s1,t.highY,s0,s2⟩
      · exact piece21 t ⟨lo,hi,s1,t.highY,s2,t.highZ⟩

theorem combine (t : Triple m N x y z a b c) : c < m/3 := by
  rcases le_total N (5/2*m) with s|s
  · exact row0 t t.low s
  rcases le_total N (3*m) with y|y
  · exact row1 t s y
  rcases le_total N (7/2*m) with g|g
  · exact row2 t y g
  exact row3 t g t.high

end Frankl.AdjacentGap
