module

public import Frankl.SextetApart

/-!
# Large cuts and common directions above twelve rows
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D : CubeFamily α} {m : α → ℕ} {w : ℕ} {a b : ℝ}

lemma Bill.big (v : Bill V D w m) (h : 18 ≤ #D) : Paid6 V D w m := by
  apply v.discount (weight_high w)
  have k : (18:ℝ) ≤ #D := by exact_mod_cast h
  by_cases t : #D ≤ 21
  · have f : 20 ≤ profileFive #D := by unfold profileFive;split_ifs <;> omega
    have z : (20:ℝ) ≤ total V D := (show (20:ℝ) ≤ profileFive #D by exact_mod_cast f).trans
      (v.minimum t)
    linarith only [z,v.flat,k]
  have a : (#D:ℝ) ≤ 32 := by exact_mod_cast v.high
  linarith only [v.tail (by omega),v.flat,a]

lemma Bill.seventeen (v : Bill V D w m) (h : #D = 17) : Paid6 V D w m := by
  apply v.discount (weight_high w)
  rw [h]
  push_cast
  rcases le_or_gt 20 (total V D) with s|s
  · linarith only [v.flat,s]
  obtain ⟨i,hi,e⟩ := v.reflect h s
  have k := v.minimum (by omega)
  rw [h] at k
  norm_num [profileFive] at k
  have t := v.rest i hi
  have u := omit_bound i D (k:=1) (by rw [e,h];norm_num)
  have z := v.single hi (q11 (by omega))
  rw [e] at z
  linarith only [z,k]

lemma Bill.upperCommon (v : Bill V D w m) (hi : i ∈ V) (u : mark i D = #D)
    (l : 13 ≤ #D) (h : #D ≤ 16) : Paid6 V D w m := by
  have t := nondecreasing (v.atPeak hi u).2
  have a := v.single hi t
  have k := v.minimum (by omega)
  have f := weight_high w
  have g := v.highFee
  rw [u] at a
  rw [Paid6]
  rcases (show #D=13 ∨ #D=14 ∨ #D=15 ∨ #D=16 by omega) with n|n|n|n
  · rw [n] at a k ⊢
    norm_num [profileFive] at a k ⊢
    linarith only [a,k,w13 (n ▸ g)]
  all_goals
    rw [n] at a k ⊢
    norm_num [profileFive] at a k ⊢
    linarith only [a,k,f]

end Frankl.EndpointFC
