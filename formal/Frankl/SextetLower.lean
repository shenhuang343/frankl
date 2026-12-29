module

public import Frankl.SextetMiddle

/-!
# A second large direction on low boundary cuts
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D : CubeFamily α} {m : α → ℕ} {w : ℕ} {a b : ℝ}

lemma Bill.nine (v : Bill V D w m) (hi : i ∈ V) (u : mark i D = #D)
    (h : #D = 9) : Paid6 V D w m := by
  have p := (v.atPeak hi u).1
  have l := v.lowFee
  have f := v.highFee
  apply v.discount (w9 (by omega))
  rw [h]
  push_cast
  rcases le_or_gt 21 (total V D) with t|t
  · rcases p.eq_or_lt with e|e
    · have k (j) (hj : j ∈ V) (ne : i ≠ j) (d : 0 < mark j D) :
          86 ≤ weight6 (m j) := by
        have a := (v.shift i hi u (by omega) j hj ne).2.2 e.symm
        have z := omit_pos (k:=4) (by omega) d
        exact q11 (by omega)
      have a := v.focus hi (q12 p) k
      rw [u,h] at a
      push_cast at a
      linarith only [a,t]
    have a := v.single hi (q13 e)
    rw [u,h] at a
    push_cast at a
    linarith only [a,t]
  obtain ⟨j,hj,ne,d⟩ := v.buddy hi u (by omega) (by rw [h];push_cast;linarith only [t])
  have s := v.minimum (by omega)
  rw [h] at s
  norm_num [profileFive] at s
  have b := omit_bound j D (k:=1) (by rw [d,h];norm_num)
  by_cases g : 14 ≤ m i
  · have z := v.rest j hj
    have a := v.twice hi hj ne (q14 g) (q11 (by omega))
    rw [d,u,h] at a
    push_cast at a
    linarith only [a,s]
  obtain ⟨x,_,z⟩ := v.shift i hi u (by omega) j hj ne
  rcases p.eq_or_lt with e|e
  · have := z e.symm
    have a := v.twice hi hj ne (q12 p) (q14 (by omega))
    rw [d,u,h] at a
    push_cast at a
    linarith only [a,s]
  have a := v.twice hi hj ne (q13 e) (q12 (by omega))
  rw [d,u,h] at a
  push_cast at a
  linarith only [a,s]

lemma Bill.ten (v : Bill V D w m) (hi : i ∈ V) (u : mark i D = #D)
    (h : #D = 10) : Paid6 V D w m := by
  have p := (v.atPeak hi u).1
  have f := v.highFee
  have s := v.minimum (by omega)
  rw [h] at s
  norm_num [profileFive] at s
  have y := v.single hi (q12 p)
  rw [u,h] at y
  push_cast at y
  by_cases x : w ≤ 9
  · apply v.discount (w9 x)
    rw [h]
    push_cast
    linarith only [s,y]
  apply v.discount (w10 (by omega))
  rw [h]
  push_cast
  rcases le_or_gt 22 (total V D) with t|t
  · linarith only [t,y]
  obtain ⟨j,hj,ne,d⟩ := v.buddy hi u h.le (by rw [h];push_cast;linarith only [t])
  have b := omit_bound j D (k:=2) (by rw [d,h];norm_num)
  by_cases g : 14 ≤ m i
  · have z := v.rest j hj
    have a := v.twice hi hj ne (q14 g) (q10 (by omega))
    rw [d,u,h] at a
    push_cast at a
    linarith only [a,s]
  obtain ⟨k,_,z⟩ := v.shift i hi u (by omega) j hj ne
  rcases p.eq_or_lt with e|e
  · have := z e.symm
    have a := v.twice hi hj ne (q12 p) (q14 (by omega))
    rw [d,u,h] at a
    push_cast at a
    linarith only [a,s]
  have a := v.twice hi hj ne (q13 e) (q11 (by omega))
  rw [d,u,h] at a
  push_cast at a
  linarith only [a,s]

theorem Bill.paid (v : Bill V D w m) : Paid6 V D w m := by
  have l := v.low
  by_cases h : 18 ≤ #D
  · exact v.big h
  by_cases y : #D = 17
  · exact v.seventeen y
  by_cases u : ∃ i ∈ V, mark i D = #D
  · obtain ⟨i,hi,e⟩ := u
    rcases (show #D=9 ∨ #D=10 ∨ #D=11 ∨ #D=12 ∨ 13≤#D by omega) with a|a|a|a|a
    · exact v.nine hi e a
    · exact v.ten hi e a
    · exact v.eleven hi e a
    · exact v.twelve hi e a
    exact v.upperCommon hi e a (by omega)
  exact v.apart ⟨v.toCutFive,by omega,fun i hi e => u ⟨i,hi,e⟩⟩

end Frankl.EndpointFC
