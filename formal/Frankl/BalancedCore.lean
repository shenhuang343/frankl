module

public import Frankl.BalancedPairs

/-!
# Obtaining a pair on a dense marked set with no singleton
-/

@[expose] public section
namespace Frankl.EqualFaces
open Finset LocalWeights StopEvents Classes SingleFace DenseFC SharpFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


abbrev Dense (V : Finset α) (H : CubeFamily α) : Prop :=
  5*2^#V ≤ 18*#(H ∩ V.powerset)

def NoSingle (V : Finset α) (H : CubeFamily α) :=
  ∀ i ∈ V, ({i} : Finset α) ∉ H

lemma AtMostHalf.mono (r : AtMostHalf V H) (s : W ⊆ V) : AtMostHalf W H :=
  fun _ h => r _ (s h)

omit [DecidableEq α] in
lemma NoSingle.mono (r : NoSingle V H) (s : W ⊆ V) : NoSingle W H :=
  fun _ h => r _ (s h)

omit [DecidableEq α] in
lemma large_row (z : NoSingle V H) (x : X ∈ H) (s : X ⊆ V) (p : X ≠ ∅) : 2 ≤ #X := by
  have b := card_pos.mpr (ne_empty_iff_nonempty.mp p)
  by_contra! l
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show #X = 1 by omega)
  exact z _ (singleton_subset_iff.mp s) x

lemma tiny_pair (z : NoSingle W H) (m : 2 ≤ #W) (u : #W ≤ 3) (d : Dense W H) :
    ∃ i ∈ W, ∃ j ∈ W.erase i, ({i,j} : Finset α) ∈ H := by
  have t : ∃ X ∈ H ∩ W.powerset, #X = 2 := by
    by_contra! b
    have only (X) (x : X ∈ H ∩ W.powerset) (n : X ≠ ∅) : 3 ≤ #X :=
      lt_of_le_of_ne (large_row z (mem_inter.mp x).1 (mem_powerset.mp (mem_inter.mp x).2) n)
        (Ne.symm (b X x))
    unfold Dense at d
    rcases (show #W = 2 ∨ #W = 3 by omega) with e|e
    · have a : H ∩ W.powerset ⊆ {∅} := by
        intro X x
        refine mem_singleton.mpr ?_
        by_contra h
        have := only X x h
        have := card_le_card (mem_powerset.mp (mem_inter.mp x).2)
        omega
      have g := card_le_card a
      rw [e] at d
      rw [card_singleton] at g
      omega
    have a : H ∩ W.powerset ⊆ {W,∅} := by
      intro X x
      by_cases h : X = ∅
      · exact mem_insert_of_mem (mem_singleton.mpr h)
      exact mem_insert.mpr (Or.inl (eq_of_subset_of_card_le
        (mem_powerset.mp (mem_inter.mp x).2) (by rw [e];exact only X x h)))
    have g := (card_le_card a).trans (card_insert_le ..)
    rw [e] at d
    rw [card_singleton] at g
    omega
  obtain ⟨X,x,b⟩ := t
  obtain ⟨i,j,w,rfl⟩ := card_eq_two.mp b
  have y := insert_subset_iff.mp (mem_powerset.mp (mem_inter.mp x).2)
  exact ⟨i,y.1,j,mem_erase.mpr ⟨w.symm,singleton_subset_iff.mp y.2⟩,(mem_inter.mp x).1⟩


theorem pair_forced (z : NoSingle V H) (m : 2 ≤ #V) (d : Dense V H)
    (c : Joined H) (a : ∅ ∈ H) (r : AtMostHalf V H) :
    ∃ i ∈ V, ∃ j ∈ V.erase i, ({i,j} : Finset α) ∈ H := by
  let D := V.powerset.filter fun W => 2 ≤ #W ∧ Dense W H
  have v : V ∈ D := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,m,d⟩
  obtain ⟨W,w,e⟩ := exists_min_image D card ⟨V,v⟩
  obtain ⟨s,n,g⟩ := mem_filter.mp w
  have t := mem_powerset.mp s
  suffices b : ∃ i ∈ W, ∃ j ∈ W.erase i, ({i,j} : Finset α) ∈ H by
    obtain ⟨i,hi,j,hj,h⟩ := b
    exact ⟨i,t hi,j,mem_erase.mpr ⟨(mem_erase.mp hj).1,t (mem_of_mem_erase hj)⟩,h⟩
  by_cases b : #W ≤ 3
  · exact tiny_pair (z.mono t) n b g
  have l (X) (x : X ⊆ W) (p : 2 ≤ #X) (y : #X < #W) :
      18*#(H ∩ W.powerset ∩ X.powerset) ≤ 5*2^#X := by
    rw [inter_assoc,inter_eq_right.mpr (powerset_mono.mpr x)]
    by_contra! u
    exact y.not_ge (e X (mem_filter.mpr ⟨mem_powerset.mpr (x.trans t),p,u.le⟩))
  have k : Hits W (H ∩ W.powerset) := by
    refine min_hits inter_subset_right g ?_ ?_
    · intro i hi
      have := card_erase_add_one hi
      exact l _ (erase_subset ..) (by omega) (by omega)
    intro i hi j hj
    have := card_erase_add_one hi
    have := card_erase_add_one hj
    exact l _ ((erase_subset ..).trans (erase_subset ..)) (by omega) (by omega)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #W by omega)
  obtain ⟨j,hj,h⟩ := twins inter_subset_right k n inter_subset_left c a (r.mono t) hi (z _ (t hi))
  exact ⟨i,hi,j,hj,h.1⟩

end Frankl.EqualFaces
