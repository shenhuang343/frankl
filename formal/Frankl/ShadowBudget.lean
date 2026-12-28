module

public import Frankl.OmissionCost

/-!
# Five linear estimates for the upper face at a minimum shadow
-/

@[expose] public section
namespace Frankl.MinimumShadow
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- N is the size of the remaining cube, h the shadow, b the number of rows,
o the sum of the class bounds and T the signed surplus of the upper face. -/
structure Facts (N h b o T : ℝ) : Prop where
  pos : 0 < N
  h0 : 0 ≤ h
  small : 3*h ≤ N
  o0 : 0 ≤ o
  line (d : ℕ) : o ≤ (d-1:ℝ)*b+h/2^d
  base : 2*b-o ≤ T
  six : 6*h ≤ N → 3*b-o ≤ T
  five : 5*h ≤ N → 5/2*b-o ≤ T
  rates : N ≤ 6*h → (2*h-N)*o ≤ 2*(N-h)*T ∧ (3*h-N)*o ≤ (N-h)*T

theorem budget (p : B ⊆ V.powerset) (s : Stable A B) (d : Controls V A B)
    (small : 3*#(cone V B) ≤ 2^#V) :
    Facts (2^#V) #(cone V B) #B (cost (dual V B)) (surplus V B) :=
  ⟨by positivity,by positivity,by exact_mod_cast small,positive_cost _,cost_linear p s.1,
    lower_two p s.1 small,fun l => lower_three p s.1 (by exact_mod_cast l),
    fun l => lower_fifth p s.1 (by exact_mod_cast l),
    fun l => controls_entry p s d (by exact_mod_cast l) small⟩

variable {N h b o T : ℝ}

lemma Facts.five_rate (f : Facts N h b o T) (large : N ≤ 5*h) : -(3/8)*o ≤ T := by
  have a := (f.rates (by linarith only [large,f.h0])).1
  apply le_of_mul_le_mul_left _ (show 0 < N-h by linarith only [f.pos,f.small])
  linarith only [a,mul_le_mul_of_nonneg_right large f.o0]

lemma Facts.four_rate (f : Facts N h b o T) (large : N ≤ 4*h) : -(1/3)*o ≤ T := by
  have a := (f.rates (by linarith only [large,f.h0])).2
  apply le_of_mul_le_mul_left _ (show 0 < N-h by linarith only [f.pos,f.small])
  linarith only [a,mul_le_mul_of_nonneg_right large f.o0]

lemma Facts.high_rate (f : Facts N h b o T) (large : 3*N ≤ 10*h) : -(1/4)*o ≤ T := by
  have a := (f.rates (by linarith only [large,f.h0])).2
  apply le_of_mul_le_mul_left _ (show 0 < N-h by linarith only [f.pos,f.small])
  have z := mul_le_mul_of_nonneg_right large f.o0
  have e := mul_nonneg f.h0 f.o0
  linarith only [a,z,e]

lemma Facts.zero (f : Facts N h b o T) : -T ≤ N/32 := by
  have c := f.line 3
  norm_num at c
  rcases le_total (4*h) N with l|l
  · linarith only [l,c,f.base]
  have y := f.line 2
  norm_num at y
  have u := (f.rates (by linarith only [l,f.h0])).2
  have a := mul_le_mul_of_nonneg_left f.base (sub_nonneg.mpr f.small)
  have v := mul_le_mul_of_nonneg_left y (sub_nonneg.mpr f.small)
  have z := mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ 6*h-N by linarith only [l,f.h0])
  apply le_of_mul_le_mul_left _ (show 0 < 4*N-8*h by linarith only [f.small,f.pos])
  linarith only [z,a,v,u]

lemma Facts.middle (f : Facts N h b o T) (lb : N ≤ 6*h) (ub : 4*h ≤ N) :
    -b-T ≤ N/156 := by
  have a := (f.rates lb).1
  have y := f.line 3
  have z := f.line 4
  norm_num at y z
  have w := mul_le_mul_of_nonneg_left y (show 0 ≤ N-4*h by linarith only [ub])
  have t := mul_le_mul_of_nonneg_left z f.h0
  have u := sq_nonneg (234*h-43*N)
  have v := sq_nonneg N
  apply le_of_mul_le_mul_left _ (show 0 < N-h by linarith only [f.pos,f.small])
  linarith only [a,w,t,u,v]

lemma Facts.neg_one (f : Facts N h b o T) : -b-T ≤ N/156 := by
  rcases le_total (6*h) N with s|s
  · have g := f.line 5
    norm_num at g
    linarith only [g,f.six s,s,f.pos]
  rcases le_total (4*h) N with p|p
  · exact f.middle s p
  rcases le_total (10*h) (3*N) with k|k
  · have g := f.line 4
    norm_num at g
    linarith only [g,f.four_rate p,k,f.pos]
  have g := f.line 5
  norm_num at g
  linarith only [g,f.high_rate k,f.small,f.pos]


lemma Facts.one (f : Facts N h b o T) : b-T ≤ N/12 := by
  have g := f.line 2
  norm_num at g
  linarith only [g,f.base,f.small]

lemma Facts.two (f : Facts N h b o T) : 2*b-T ≤ N/6 := by
  have g := f.line 1
  norm_num at g
  linarith only [g,f.base,f.small]

lemma Facts.three (f : Facts N h b o T) : 3*b-T ≤ N/3 := by
  have g := f.line 0
  norm_num at g
  linarith only [g,f.base,f.small]

end Frankl.MinimumShadow
