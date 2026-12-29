module

public import Frankl.QuintConsequence

/-!
# Edge profiles between nine and twenty-one points of the five-cube
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D : CubeFamily α}

structure CutFive (V : Finset α) (D : CubeFamily α) : Prop where
  size : #V = 5
  fit : D ⊆ V.powerset
  up : Rising V D
  low : 9 ≤ #D

lemma CutFive.high (v : CutFive V D) : #D ≤ 32 := by
  have t := (card_le_card v.fit).trans_eq (card_powerset V)
  rwa [v.size] at t

lemma CutFive.pos (v : CutFive V D) (i : α) (hi : i ∈ V) : 0 ≤ mark i D :=
  mark_nonneg v.fit v.up hi

lemma CutFive.count (v : CutFive V D) : #(V.powerset \ D) + #D = 32 := by
  rw [card_sdiff_add_card_eq_card v.fit,card_powerset,v.size]
  decide

lemma CutFive.profile (v : CutFive V D) : (phi 5 #D:ℝ) ≤ total V D := by
  have h := profile_mark v.fit v.up
  have e : #(V.powerset \ D) = 2^5-#D := by have := v.count;omega
  rwa [v.size,e,reflection v.high] at h

lemma CutFive.tail (v : CutFive V D) (h : 22 ≤ #D) :
    2*(32-(#D:ℝ)) ≤ total V D := by
  have b := third (r:=5) (k:=#(V.powerset \ D)) (by have := v.count;omega)
  have e : 2*(#(V.powerset \ D):ℝ) ≤ phi #V #(V.powerset \ D) := by
    rw [v.size]
    exact_mod_cast b
  have t := e.trans (profile_mark v.fit v.up)
  rw [counts v.fit,v.size] at t
  norm_num at t
  exact t

def profileFive (h : ℕ) : ℕ :=
  if h = 16 then 16 else if h = 9 ∨ h = 15 ∨ h = 17 then 19 else
    if h = 11 ∨ h = 13 then 21 else 20

lemma short_profile {h : ℕ} (l : 9 ≤ h) (r : h ≤ 21) : (profileFive h:ℤ) ≤ phi 5 h := by
  rcases (show h=9 ∨ h=10 ∨ h=11 ∨ h=12 ∨ h=13 ∨ h=14 ∨ h=15 ∨
      h=16 ∨ h=17 ∨ h=18 ∨ h=19 ∨ h=20 ∨ h=21 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [profileFive,phi,Frankl.F]

theorem CutFive.minimum (v : CutFive V D) (h : #D ≤ 21) :
    (profileFive #D:ℝ) ≤ total V D :=
  le_trans (by exact_mod_cast short_profile v.low h) v.profile

end Frankl.EndpointFC
