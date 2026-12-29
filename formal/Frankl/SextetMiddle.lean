module

public import Frankl.SextetEnds

/-!
# Common marks at eleven and twelve rows
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D : CubeFamily α} {m : α → ℕ} {w : ℕ} {a b : ℝ}

lemma Bill.ninety (v : Bill V D w m) (hi : i ∈ V) (u : mark i D = #D)
    (p : m i = 12) (x : 11 ≤ w) (h : #D ≤ 12) :
    90*total V D ≤ score V (weight6 ∘ m) D := by
  have t (j) (hj : j ∈ V) (ne : i ≠ j) (d : 0 < mark j D) :
      90 ≤ weight6 (m j) := by
    have f := (v.shift i hi u (by omega) j hj ne).2.2 p
    have k := omit_pos (k:=5) h d
    exact q12 (by omega)
  have y := v.focus hi (q12 p.ge) t
  linarith only [y]

lemma Bill.eleven (v : Bill V D w m) (hi : i ∈ V) (u : mark i D = #D)
    (h : #D = 11) : Paid6 V D w m := by
  have f := v.highFee
  have s := v.minimum (by omega)
  rw [h] at s
  norm_num [profileFive] at s
  have y := (v.atPeak hi u).1
  by_cases x : w ≤ 10
  · apply v.discount (w10 x)
    have a := v.single hi (q12 y)
    rw [u,h] at a
    rw [h]
    push_cast at a ⊢
    linarith only [a,s]
  apply v.discount (w11 (by omega))
  rw [h]
  push_cast
  rcases y.eq_or_lt with e|e
  · linarith only [v.ninety hi u e.symm (by omega) (by omega),s]
  have a := v.single hi (q13 e)
  rw [u,h] at a
  push_cast at a
  linarith only [a,s]

lemma Bill.twelve (v : Bill V D w m) (hi : i ∈ V) (u : mark i D = #D)
    (h : #D = 12) : Paid6 V D w m := by
  have f := v.highFee
  have s := v.minimum (by omega)
  rw [h] at s
  norm_num [profileFive] at s
  have y := (v.atPeak hi u).1
  by_cases x : w ≤ 10
  · apply v.discount (w10 x)
    have a := v.single hi (q12 y)
    rw [u,h] at a
    rw [h]
    push_cast at a ⊢
    linarith only [a,s]
  have r : w ≤ 12 := by omega
  rcases y.eq_or_lt with e|e
  · apply v.discount (w12 r)
    rw [h]
    push_cast
    linarith only [v.ninety hi u e.symm (by omega) h.le,s]
  by_cases g : w ≤ 11
  · apply v.discount (w11 g)
    have a := v.single hi (q13 e)
    rw [u,h] at a
    rw [h]
    push_cast at a ⊢
    linarith only [a,s]
  apply v.discount (w12 r)
  rw [h]
  push_cast
  by_cases t : 14 ≤ m i
  · have a := v.single hi (q14 t)
    rw [u,h] at a
    push_cast at a
    linarith only [a,s]
  have k (j) (hj : j ∈ V) (ne : i ≠ j) (d : 0 < mark j D) :
      81 ≤ weight6 (m j) := by
    have f := (v.shift i hi u (by omega) j hj ne).2.1
    have z := omit_pos (k:=5) h.le d
    exact q10 (by omega)
  have a := v.focus hi (q13 e) k
  rw [u,h] at a
  push_cast at a
  linarith only [a,s]

end Frankl.EndpointFC
