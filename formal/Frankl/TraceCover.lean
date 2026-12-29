module

public import Frankl.TraceCases30

/-!
# Successive splits covering all three count ranges and all four scales
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

variable {m N x y z a b c g : ℝ}

set_option maxHeartbeats 1000000

lemma section00 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (dl : (7/4)*m ≤ N) (dh : N ≤ 2*m) : g < m/4 := by
  have s := first_edges t
  have al : (7/2)*y ≤ 2*N := by linarith only [dl,s.2.2.2]
  have bl : 7*z ≤ 2*(2*N) := by linarith only [dl,t.endZ]
  rcases le_total (2*(2*N)) ((17/2)*z) with le0|ge0
  · exact region0 t w ⟨dl,dh,s.1,s.2.1,s.2.2.1,s.2.2.2,al,Or.inl rfl,bl,Or.inr le0⟩
  · rcases le_total (2*(2*N)) (9*z) with le1|ge1
    · exact region1 t w ⟨dl,dh,s.1,s.2.1,s.2.2.1,s.2.2.2,al,Or.inl rfl,ge0,Or.inr le1⟩
    · rcases le_total x ((1/2)*m) with le2|ge2
      · rcases le_total y ((13/20)*m) with le3|ge3
        · rcases le_total y ((3/10)*m) with le4|ge4
          · exact region2 t w ⟨dl,dh,s.1,le2,s.2.2.1,le4,al,Or.inl rfl,ge1,Or.inl rfl⟩
          · rcases le_total (2*N) (5*y) with le5|ge5
            · exact region3 t w ⟨dl,dh,s.1,le2,ge4,le3,al,Or.inr le5,ge1,Or.inl rfl⟩
            · rcases le_total (2*(2*N)) (10*z) with le6|ge6
              · rcases le_total y ((11/20)*m) with le7|ge7
                · exact region4 t w ⟨dl,dh,s.1,le2,ge4,le7,ge5,Or.inl rfl,ge1,Or.inr le6⟩
                · exact region5 t w ⟨dl,dh,s.1,le2,ge7,le3,ge5,Or.inl rfl,ge1,Or.inr le6⟩
              · rcases le_total y ((7/20)*m) with le8|ge8
                · rcases le_total (2*(2*N)) (11*z) with le9|ge9
                  · exact region6 t w ⟨dl,dh,s.1,le2,ge4,le8,ge5,Or.inl rfl,ge6,Or.inr le9⟩
                  · exact region7 t w ⟨dl,dh,s.1,le2,ge4,le8,ge5,Or.inl rfl,ge9,Or.inl rfl⟩
                · rcases le_total (2*N) (6*y) with le10|ge10
                  · rcases le_total x ((1/4)*m) with le11|ge11
                    · exact region8 t w ⟨dl,dh,s.1,le11,ge8,le3,ge5,Or.inr le10,ge6,Or.inl rfl⟩
                    · exact region9 t w ⟨dl,dh,ge11,le2,ge8,le3,ge5,Or.inr le10,ge6,Or.inl rfl⟩
                  · rcases le_total (2*N) (11*y) with le12|ge12
                    · rcases le_total x ((1/4)*m) with le13|ge13
                      · exact region10 t w ⟨dl,dh,s.1,le13,ge8,le3,ge10,Or.inr le12,ge6,Or.inl rfl⟩
                      · rcases le_total (2*(2*N)) ((23/2)*z) with le14|ge14
                        · rcases le_total (2*N) ((15/2)*y) with le15|ge15
                          · rcases le_total x ((7/20)*m) with le16|ge16
                            · exact region11 t w ⟨dl,dh,ge13,le16,ge8,le3,ge10,Or.inr le15,ge6,Or.inr le14⟩
                            · exact region12 t w ⟨dl,dh,ge16,le2,ge8,le3,ge10,Or.inr le15,ge6,Or.inr le14⟩
                          · exact region13 t w ⟨dl,dh,ge13,le2,ge8,le3,ge15,Or.inr le12,ge6,Or.inr le14⟩
                        · rcases le_total x ((2/5)*m) with le17|ge17
                          · rcases le_total (2*N) ((15/2)*y) with le18|ge18
                            · exact region14 t w ⟨dl,dh,ge13,le17,ge8,le3,ge10,Or.inr le18,ge14,Or.inl rfl⟩
                            · rcases le_total (2*(2*N)) ((25/2)*z) with le19|ge19
                              · rcases le_total x ((7/20)*m) with le20|ge20
                                · exact region15 t w ⟨dl,dh,ge13,le20,ge8,le3,ge18,Or.inr le12,ge14,Or.inr le19⟩
                                · exact region16 t w ⟨dl,dh,ge20,le17,ge8,le3,ge18,Or.inr le12,ge14,Or.inr le19⟩
                              · rcases le_total (2*N) ((17/2)*y) with le21|ge21
                                · rcases le_total (2*N) (8*y) with le22|ge22
                                  · exact region17 t w ⟨dl,dh,ge13,le17,ge8,le3,ge18,Or.inr le22,ge19,Or.inl rfl⟩
                                  · rcases le_total x ((7/20)*m) with le23|ge23
                                    · exact region18 t w ⟨dl,dh,ge13,le23,ge8,le3,ge22,Or.inr le21,ge19,Or.inl rfl⟩
                                    · rcases le_total (2*(2*N)) ((27/2)*z) with le24|ge24
                                      · rcases le_total N ((29/16)*m) with le25|ge25
                                        · exact region19 t w ⟨dl,le25,ge23,le17,ge8,le3,ge22,Or.inr le21,ge19,Or.inr le24⟩
                                        · exact region20 t w ⟨ge25,dh,ge23,le17,ge8,le3,ge22,Or.inr le21,ge19,Or.inr le24⟩
                                      · exact region21 t w ⟨dl,dh,ge23,le17,ge8,le3,ge22,Or.inr le21,ge24,Or.inl rfl⟩
                                · exact region22 t w ⟨dl,dh,ge13,le17,ge8,le3,ge21,Or.inr le12,ge19,Or.inl rfl⟩
                          · rcases le_total (2*(2*N)) (12*z) with le26|ge26
                            · exact region23 t w ⟨dl,dh,ge17,le2,ge8,le3,ge10,Or.inr le12,ge14,Or.inr le26⟩
                            · exact region24 t w ⟨dl,dh,ge17,le2,ge8,le3,ge10,Or.inr le12,ge26,Or.inl rfl⟩
                    · rcases le_total (2*(2*N)) (11*z) with le27|ge27
                      · exact region25 t w ⟨dl,dh,s.1,le2,ge8,le3,ge12,Or.inl rfl,ge6,Or.inr le27⟩
                      · exact region26 t w ⟨dl,dh,s.1,le2,ge8,le3,ge12,Or.inl rfl,ge27,Or.inl rfl⟩
        · exact region27 t w ⟨dl,dh,s.1,le2,ge3,s.2.2.2,al,Or.inl rfl,ge1,Or.inl rfl⟩
      · exact region28 t w ⟨dl,dh,ge2,s.2.1,s.2.2.1,s.2.2.2,al,Or.inl rfl,ge1,Or.inl rfl⟩

lemma section01 (t : Frame m N x y z a b c g) (w : x ≤ 9 ∧ 10 ≤ y)
    (dl : (7/4)*m ≤ N) (dh : N ≤ 2*m) : g < m/4 := by
  have s := first_edges t
  have al : (7/2)*y ≤ 2*N := by linarith only [dl,s.2.2.2]
  have bl : 7*z ≤ 2*(2*N) := by linarith only [dl,t.endZ]
  rcases le_total (2*(2*N)) (8*z) with le0|ge0
  · exact region29 t w ⟨dl,dh,s.1,s.2.1,s.2.2.1,s.2.2.2,al,Or.inl rfl,bl,Or.inr le0⟩
  · rcases le_total (2*N) ((17/2)*y) with le1|ge1
    · exact region30 t w ⟨dl,dh,s.1,s.2.1,s.2.2.1,s.2.2.2,al,Or.inr le1,ge0,Or.inl rfl⟩
    · rcases le_total (2*(2*N)) (12*z) with le2|ge2
      · exact region31 t w ⟨dl,dh,s.1,s.2.1,s.2.2.1,s.2.2.2,ge1,Or.inl rfl,ge0,Or.inr le2⟩
      · exact region32 t w ⟨dl,dh,s.1,s.2.1,s.2.2.1,s.2.2.2,ge1,Or.inl rfl,ge2,Or.inl rfl⟩

lemma section02 (t : Frame m N x y z a b c g) (w : y ≤ 9)
    (dl : (7/4)*m ≤ N) (dh : N ≤ 2*m) : g < m/4 := by
  have s := first_edges t
  have al : (7/2)*y ≤ 2*N := by linarith only [dl,s.2.2.2]
  have bl : 7*z ≤ 2*(2*N) := by linarith only [dl,t.endZ]
  rcases le_total (2*(2*N)) (9*z) with le0|ge0
  · exact region33 t w ⟨dl,dh,s.1,s.2.1,s.2.2.1,s.2.2.2,al,Or.inl rfl,bl,Or.inr le0⟩
  · exact region34 t w ⟨dl,dh,s.1,s.2.1,s.2.2.1,s.2.2.2,al,Or.inl rfl,ge0,Or.inl rfl⟩

lemma section10 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (dl : 2*m ≤ N) (dh : N ≤ (5/2)*m) : g < m/4 := by
  have s := first_edges t
  have al : 4*y ≤ 2*N := by linarith only [dl,s.2.2.2]
  have bl : 8*z ≤ 2*(2*N) := by linarith only [dl,t.endZ]
  rcases le_total (2*(2*N)) ((21/2)*z) with le0|ge0
  · rcases le_total y ((9/20)*m) with le1|ge1
    · exact region35 t w ⟨dl,dh,s.1,s.2.1,s.2.2.1,le1,al,Or.inl rfl,bl,Or.inr le0⟩
    · exact region36 t w ⟨dl,dh,s.1,s.2.1,ge1,s.2.2.2,al,Or.inl rfl,bl,Or.inr le0⟩
  · rcases le_total x ((11/20)*m) with le2|ge2
    · rcases le_total y ((3/10)*m) with le3|ge3
      · exact region37 t w ⟨dl,dh,s.1,le2,s.2.2.1,le3,al,Or.inl rfl,ge0,Or.inl rfl⟩
      · rcases le_total y ((3/4)*m) with le4|ge4
        · rcases le_total (2*N) (6*y) with le5|ge5
          · exact region38 t w ⟨dl,dh,s.1,le2,ge3,le4,al,Or.inr le5,ge0,Or.inl rfl⟩
          · rcases le_total (2*N) (16*y) with le6|ge6
            · rcases le_total x ((1/4)*m) with le7|ge7
              · exact region39 t w ⟨dl,dh,s.1,le7,ge3,le4,ge5,Or.inr le6,ge0,Or.inl rfl⟩
              · rcases le_total (2*N) ((13/2)*y) with le8|ge8
                · exact region40 t w ⟨dl,dh,ge7,le2,ge3,le4,ge5,Or.inr le8,ge0,Or.inl rfl⟩
                · rcases le_total (2*(2*N)) ((25/2)*z) with le9|ge9
                  · rcases le_total (2*N) (8*y) with le10|ge10
                    · rcases le_total x ((7/20)*m) with le11|ge11
                      · exact region41 t w ⟨dl,dh,ge7,le11,ge3,le4,ge8,Or.inr le10,ge0,Or.inr le9⟩
                      · exact region42 t w ⟨dl,dh,ge11,le2,ge3,le4,ge8,Or.inr le10,ge0,Or.inr le9⟩
                    · exact region43 t w ⟨dl,dh,ge7,le2,ge3,le4,ge10,Or.inr le6,ge0,Or.inr le9⟩
                  · rcases le_total (2*N) ((17/2)*y) with le12|ge12
                    · rcases le_total x ((7/20)*m) with le13|ge13
                      · exact region44 t w ⟨dl,dh,ge7,le13,ge3,le4,ge8,Or.inr le12,ge9,Or.inl rfl⟩
                      · exact region45 t w ⟨dl,dh,ge13,le2,ge3,le4,ge8,Or.inr le12,ge9,Or.inl rfl⟩
                    · rcases le_total (2*(2*N)) ((27/2)*z) with le14|ge14
                      · exact region46 t w ⟨dl,dh,ge7,le2,ge3,le4,ge12,Or.inr le6,ge9,Or.inr le14⟩
                      · rcases le_total x ((2/5)*m) with le15|ge15
                        · exact region47 t w ⟨dl,dh,ge7,le15,ge3,le4,ge12,Or.inr le6,ge14,Or.inl rfl⟩
                        · rcases le_total x ((9/20)*m) with le16|ge16
                          · exact region48 t w ⟨dl,dh,ge15,le16,ge3,le4,ge12,Or.inr le6,ge14,Or.inl rfl⟩
                          · exact region49 t w ⟨dl,dh,ge16,le2,ge3,le4,ge12,Or.inr le6,ge14,Or.inl rfl⟩
            · exact region50 t w ⟨dl,dh,s.1,le2,ge3,le4,ge6,Or.inl rfl,ge0,Or.inl rfl⟩
        · exact region51 t w ⟨dl,dh,s.1,le2,ge4,s.2.2.2,al,Or.inl rfl,ge0,Or.inl rfl⟩
    · exact region52 t w ⟨dl,dh,ge2,s.2.1,s.2.2.1,s.2.2.2,al,Or.inl rfl,ge0,Or.inl rfl⟩

lemma section11 (t : Frame m N x y z a b c g) (w : x ≤ 9 ∧ 10 ≤ y)
    (dl : 2*m ≤ N) (dh : N ≤ (5/2)*m) : g < m/4 := by
  have s := first_edges t
  have al : 4*y ≤ 2*N := by linarith only [dl,s.2.2.2]
  have bl : 8*z ≤ 2*(2*N) := by linarith only [dl,t.endZ]
  rcases le_total (2*N) (8*y) with le0|ge0
  · exact region53 t w ⟨dl,dh,s.1,s.2.1,s.2.2.1,s.2.2.2,al,Or.inr le0,bl,Or.inl rfl⟩
  · rcases le_total (2*(2*N)) (12*z) with le1|ge1
    · exact region54 t w ⟨dl,dh,s.1,s.2.1,s.2.2.1,s.2.2.2,ge0,Or.inl rfl,bl,Or.inr le1⟩
    · exact region55 t w ⟨dl,dh,s.1,s.2.1,s.2.2.1,s.2.2.2,ge0,Or.inl rfl,ge1,Or.inl rfl⟩

lemma section12 (t : Frame m N x y z a b c g) (w : y ≤ 9)
    (dl : 2*m ≤ N) (dh : N ≤ (5/2)*m) : g < m/4 := by
  have s := first_edges t
  have al : 4*y ≤ 2*N := by linarith only [dl,s.2.2.2]
  have bl : 8*z ≤ 2*(2*N) := by linarith only [dl,t.endZ]
  exact region56 t w ⟨dl,dh,s.1,s.2.1,s.2.2.1,s.2.2.2,al,Or.inl rfl,bl,Or.inl rfl⟩

lemma section20 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (dl : (5/2)*m ≤ N) (dh : N ≤ 3*m) : g < m/4 := by
  have s := first_edges t
  have al : 5*y ≤ 2*N := by linarith only [dl,s.2.2.2]
  have bl : 10*z ≤ 2*(2*N) := by linarith only [dl,t.endZ]
  rcases le_total (2*(2*N)) (12*z) with le0|ge0
  · exact region57 t w ⟨dl,dh,s.1,s.2.1,s.2.2.1,s.2.2.2,al,Or.inl rfl,bl,Or.inr le0⟩
  · rcases le_total y ((3/4)*m) with le1|ge1
    · rcases le_total y ((7/20)*m) with le2|ge2
      · exact region58 t w ⟨dl,dh,s.1,s.2.1,s.2.2.1,le2,al,Or.inl rfl,ge0,Or.inl rfl⟩
      · rcases le_total x ((1/2)*m) with le3|ge3
        · rcases le_total (2*N) (9*y) with le4|ge4
          · rcases le_total x ((7/20)*m) with le5|ge5
            · exact region59 t w ⟨dl,dh,s.1,le5,ge2,le1,al,Or.inr le4,ge0,Or.inl rfl⟩
            · exact region60 t w ⟨dl,dh,ge5,le3,ge2,le1,al,Or.inr le4,ge0,Or.inl rfl⟩
          · rcases le_total (2*(2*N)) ((27/2)*z) with le6|ge6
            · exact region61 t w ⟨dl,dh,s.1,le3,ge2,le1,ge4,Or.inl rfl,ge0,Or.inr le6⟩
            · rcases le_total x ((7/20)*m) with le7|ge7
              · exact region62 t w ⟨dl,dh,s.1,le7,ge2,le1,ge4,Or.inl rfl,ge6,Or.inl rfl⟩
              · rcases le_total (2*N) (10*y) with le8|ge8
                · exact region63 t w ⟨dl,dh,ge7,le3,ge2,le1,ge4,Or.inr le8,ge6,Or.inl rfl⟩
                · rcases le_total (2*(2*N)) ((29/2)*z) with le9|ge9
                  · exact region64 t w ⟨dl,dh,ge7,le3,ge2,le1,ge8,Or.inl rfl,ge6,Or.inr le9⟩
                  · exact region65 t w ⟨dl,dh,ge7,le3,ge2,le1,ge8,Or.inl rfl,ge9,Or.inl rfl⟩
        · rcases le_total (2*(2*N)) ((27/2)*z) with le10|ge10
          · exact region66 t w ⟨dl,dh,ge3,s.2.1,ge2,le1,al,Or.inl rfl,ge0,Or.inr le10⟩
          · rcases le_total (2*N) ((17/2)*y) with le11|ge11
            · exact region67 t w ⟨dl,dh,ge3,s.2.1,ge2,le1,al,Or.inr le11,ge10,Or.inl rfl⟩
            · exact region68 t w ⟨dl,dh,ge3,s.2.1,ge2,le1,ge11,Or.inl rfl,ge10,Or.inl rfl⟩
    · exact region69 t w ⟨dl,dh,s.1,s.2.1,ge1,s.2.2.2,al,Or.inl rfl,ge0,Or.inl rfl⟩

lemma section21 (t : Frame m N x y z a b c g) (w : x ≤ 9 ∧ 10 ≤ y)
    (dl : (5/2)*m ≤ N) (dh : N ≤ 3*m) : g < m/4 := by
  have s := first_edges t
  have al : 5*y ≤ 2*N := by linarith only [dl,s.2.2.2]
  have bl : 10*z ≤ 2*(2*N) := by linarith only [dl,t.endZ]
  rcases le_total (2*N) ((23/2)*y) with le0|ge0
  · exact region70 t w ⟨dl,dh,s.1,s.2.1,s.2.2.1,s.2.2.2,al,Or.inr le0,bl,Or.inl rfl⟩
  · rcases le_total (2*N) ((27/2)*y) with le1|ge1
    · exact region71 t w ⟨dl,dh,s.1,s.2.1,s.2.2.1,s.2.2.2,ge0,Or.inr le1,bl,Or.inl rfl⟩
    · exact region72 t w ⟨dl,dh,s.1,s.2.1,s.2.2.1,s.2.2.2,ge1,Or.inl rfl,bl,Or.inl rfl⟩

lemma section22 (t : Frame m N x y z a b c g) (w : y ≤ 9)
    (dl : (5/2)*m ≤ N) (dh : N ≤ 3*m) : g < m/4 := by
  have s := first_edges t
  have al : 5*y ≤ 2*N := by linarith only [dl,s.2.2.2]
  have bl : 10*z ≤ 2*(2*N) := by linarith only [dl,t.endZ]
  exact region73 t w ⟨dl,dh,s.1,s.2.1,s.2.2.1,s.2.2.2,al,Or.inl rfl,bl,Or.inl rfl⟩

lemma section30 (t : Frame m N x y z a b c g) (w : 10 ≤ x)
    (dl : 3*m ≤ N) (dh : N ≤ (7/2)*m) : g < m/4 := by
  have s := first_edges t
  have al : 6*y ≤ 2*N := by linarith only [dl,s.2.2.2]
  have bl : 12*z ≤ 2*(2*N) := by linarith only [dl,t.endZ]
  rcases le_total (2*N) (8*y) with le0|ge0
  · exact region74 t w ⟨dl,dh,s.1,s.2.1,s.2.2.1,s.2.2.2,al,Or.inr le0,bl,Or.inl rfl⟩
  · rcases le_total (2*(2*N)) ((27/2)*z) with le1|ge1
    · rcases le_total x ((7/20)*m) with le2|ge2
      · exact region75 t w ⟨dl,dh,s.1,le2,s.2.2.1,s.2.2.2,ge0,Or.inl rfl,bl,Or.inr le1⟩
      · exact region76 t w ⟨dl,dh,ge2,s.2.1,s.2.2.1,s.2.2.2,ge0,Or.inl rfl,bl,Or.inr le1⟩
    · rcases le_total x ((2/5)*m) with le3|ge3
      · rcases le_total (2*N) (11*y) with le4|ge4
        · exact region77 t w ⟨dl,dh,s.1,le3,s.2.2.1,s.2.2.2,ge0,Or.inr le4,ge1,Or.inl rfl⟩
        · exact region78 t w ⟨dl,dh,s.1,le3,s.2.2.1,s.2.2.2,ge4,Or.inl rfl,ge1,Or.inl rfl⟩
      · rcases le_total x ((3/5)*m) with le5|ge5
        · rcases le_total (2*N) ((21/2)*y) with le6|ge6
          · rcases le_total (2*(2*N)) (16*z) with le7|ge7
            · exact region79 t w ⟨dl,dh,ge3,le5,s.2.2.1,s.2.2.2,ge0,Or.inr le6,ge1,Or.inr le7⟩
            · exact region80 t w ⟨dl,dh,ge3,le5,s.2.2.1,s.2.2.2,ge0,Or.inr le6,ge7,Or.inl rfl⟩
          · rcases le_total (2*(2*N)) (16*z) with le8|ge8
            · exact region81 t w ⟨dl,dh,ge3,le5,s.2.2.1,s.2.2.2,ge6,Or.inl rfl,ge1,Or.inr le8⟩
            · rcases le_total (2*N) (11*y) with le9|ge9
              · exact region82 t w ⟨dl,dh,ge3,le5,s.2.2.1,s.2.2.2,ge6,Or.inr le9,ge8,Or.inl rfl⟩
              · exact region83 t w ⟨dl,dh,ge3,le5,s.2.2.1,s.2.2.2,ge9,Or.inl rfl,ge8,Or.inl rfl⟩
        · exact region84 t w ⟨dl,dh,ge5,s.2.1,s.2.2.1,s.2.2.2,ge0,Or.inl rfl,ge1,Or.inl rfl⟩

lemma section31 (t : Frame m N x y z a b c g) (w : x ≤ 9 ∧ 10 ≤ y)
    (dl : 3*m ≤ N) (dh : N ≤ (7/2)*m) : g < m/4 := by
  have s := first_edges t
  have al : 6*y ≤ 2*N := by linarith only [dl,s.2.2.2]
  have bl : 12*z ≤ 2*(2*N) := by linarith only [dl,t.endZ]
  rcases le_total (2*N) ((17/2)*y) with le0|ge0
  · exact region85 t w ⟨dl,dh,s.1,s.2.1,s.2.2.1,s.2.2.2,al,Or.inr le0,bl,Or.inl rfl⟩
  · exact region86 t w ⟨dl,dh,s.1,s.2.1,s.2.2.1,s.2.2.2,ge0,Or.inl rfl,bl,Or.inl rfl⟩

lemma section32 (t : Frame m N x y z a b c g) (w : y ≤ 9)
    (dl : 3*m ≤ N) (dh : N ≤ (7/2)*m) : g < m/4 := by
  have s := first_edges t
  have al : 6*y ≤ 2*N := by linarith only [dl,s.2.2.2]
  have bl : 12*z ≤ 2*(2*N) := by linarith only [dl,t.endZ]
  exact region87 t w ⟨dl,dh,s.1,s.2.1,s.2.2.1,s.2.2.2,al,Or.inl rfl,bl,Or.inl rfl⟩

end Frankl.WeightedGap
