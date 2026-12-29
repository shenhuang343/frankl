module

public import Frankl.SextetScore

/-!
# Paying for a five-cube with no common mark
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D : CubeFamily α} {m : α → ℕ} {w : ℕ} {a b : ℝ}

lemma Bill.discount (v : Bill V D w m) (x : weight6 w ≤ a)
    (b : a*(32-#D) ≤ score V (weight6 ∘ m) D) : Paid6 V D w m := by
  have n : (#D:ℝ) ≤ 32 := by exact_mod_cast v.high
  exact le_trans (mul_le_mul_of_nonneg_right x (sub_nonneg.mpr n)) b

lemma large_mark {k : ℕ} (y : k ≤ #(col D i)) : 2*(k:ℝ)-#D ≤ mark i D := by
  have z : (k:ℝ) ≤ #(col D i) := by exact_mod_cast y
  rw [mark_eq]
  unfold col at z
  linarith only [z]

lemma Bill.frequency (v : Bill V D w m) (hi : i ∈ V) {k : ℕ} (x : k ≤ #(col D i)) :
    12+k ≤ m i + #D := by
  have := v.rest i hi
  have := col_withoutCol D i
  omega

lemma Bill.twoMarks (v : Bill V D w m) (y : Spread V D) (l : 10 ≤ #D)
    (h : #D ≤ 11) (s : (#D:ℝ)+12 ≤ total V D) (p : 1 ≤ #(rankRows D 2)) :
    Paid6 V D w m := by
  obtain ⟨i,hi,j,hj,e,f,g⟩ := y.single p
  have a := v.frequency hi f
  have b := v.frequency hj g
  have c := large_mark f
  have d := large_mark g
  have := v.highFee
  rcases (show #D=10 ∨ #D=11 by omega) with n|n
  · have z := v.twice hi hj e (q11 (by omega)) (q11 (by omega))
    apply v.discount (w10 (by omega))
    rw [n] at s c d ⊢
    push_cast at s c d ⊢
    linarith only [s,c,d,z]
  have z := v.twice hi hj e (q10 (by omega)) (q10 (by omega))
  apply v.discount (w11 (by omega))
  rw [n] at s c d ⊢
  push_cast at s c d ⊢
  linarith only [s,c,d,z]

lemma Bill.thirteen (v : Bill V D w m) (y : Spread V D) (h : #D = 13) :
    Paid6 V D w m := by
  have := v.highFee
  apply v.discount (w13 (by omega))
  rw [h]
  push_cast
  rcases y.thirteen h with s|⟨s,i,hi,t⟩
  · linarith only [s,v.flat]
  have a := v.frequency hi t
  have b := v.single hi (q11 (by omega))
  have c := large_mark t
  rw [h] at c
  push_cast at c
  linarith only [s,b,c]

theorem Bill.apart (v : Bill V D w m) (y : Spread V D) : Paid6 V D w m := by
  have b := v.highFee
  by_cases t : 14 ≤ #D
  · apply v.discount (weight_high w)
    have a : (14:ℝ) ≤ #D := by exact_mod_cast t
    linarith only [v.flat,y.late t,a]
  by_cases u : #D=13
  · exact v.thirteen y u
  rcases y.early (by omega) with ⟨n,s⟩|⟨n,s⟩|⟨n,h,s,p⟩
  · apply v.discount (w9 (by omega))
    rw [n]
    push_cast
    linarith only [s,v.flat]
  · by_cases a : #D≤11
    · rcases (show #D=10 ∨ #D=11 by omega) with z|z
      · apply v.discount (w10 (by omega))
        rw [z]
        push_cast
        linarith only [s,v.flat]
      by_cases c : 1 ≤ #(rankRows D 2)
      · exact v.twoMarks y n a (by rw [z];push_cast;linarith only [s]) c
      have e : 25 ≤ total V D := by exact_mod_cast y.lower (k:=25) (by omega)
      apply v.discount (w11 (by omega))
      rw [z]
      push_cast
      linarith only [e,v.flat]
    apply v.discount (w12 (by omega))
    rw [show #D=12 by omega]
    push_cast
    linarith only [s,v.flat]
  exact v.twoMarks y n h s p

end Frankl.EndpointFC
