module

public import Frankl.SharpQuarter

/-!
# Possibilities after singleton columns have been removed
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- The four cases describe the entire trace after the free factor is removed. -/
def Residual (V : Finset α) (P : CubeFamily α) :=
  (#V ≤ 2 ∧ P = {∅}) ∨
  (2 ≤ #V ∧ #V ≤ 3 ∧ ∃ X ⊆ V, 2 ≤ #X ∧ P = {∅,X}) ∨
  (#V = 4 ∧ ∃ X ⊆ V, #X = 2 ∧ P = {∅,X,V \ X,V}) ∨
  (#V = 4 ∧ ∃ X ⊆ V, ∃ Y ⊆ V, #X = 3 ∧ #Y = 3 ∧ X ≠ Y ∧ P = {∅,X,Y,V})

structure EndFamily (V : Finset α) (H : CubeFamily α) : Prop where
  enough : Enough V H
  closed : Joined H
  empty : ∅ ∈ H
  low : AtMostHalf V H
  none : NoSingle V H

lemma EndFamily.zero (t : EndFamily V H) : ∅ ∈ H ∩ V.powerset :=
  mem_inter.mpr ⟨t.empty,by simp⟩

lemma EndFamily.count (t : EndFamily V H) (n : 3 ≤ #V) :
    4*#(H ∩ V.powerset) = 2^#V := by
  apply le_antisymm _ t.enough
  by_contra! h
  rcases above_two h t.closed t.low t.none with y|⟨y,_⟩ <;> omega

lemma EndFamily.lowCount (t : EndFamily V H) (n : #V ≤ 3) :
    #(H ∩ V.powerset) ≤ 2 := by
  by_cases g : 3 ≤ #V
  · have k := t.count g
    rw [show #V=3 by omega] at k
    omega
  have a : H ∩ V.powerset ⊆ {∅,V} := by
    intro X x
    obtain ⟨b,c⟩ := mem_inter.mp x
    have z := mem_powerset.mp c
    by_cases y : X=∅
    · exact mem_insert.mpr (Or.inl y)
    have f := large_row t.none b z y
    exact mem_insert_of_mem (mem_singleton.mpr (eq_of_subset_of_card_le z (by omega)))
  exact (card_le_card a).trans ((card_insert_le ..).trans_eq (by rw [card_singleton]))

lemma EndFamily.small (t : EndFamily V H) (n : #V ≤ 3) :
    Residual V (H ∩ V.powerset) := by
  by_cases k : #(H ∩ V.powerset) ≤ 1
  · have u : #V ≤ 2 := by
      by_contra! h
      have f := t.count h
      rw [show #V=3 by omega] at f
      omega
    exact Or.inl ⟨u,(eq_of_subset_of_card_le (singleton_subset_iff.mpr t.zero)
      (by rw [card_singleton];exact k)).symm⟩
  have z := card_erase_add_one t.zero
  obtain ⟨X,x⟩ := card_pos.mp (show 0 < #((H ∩ V.powerset).erase ∅) by omega)
  obtain ⟨y,b⟩ := mem_erase.mp x
  obtain ⟨a,g⟩ := mem_inter.mp b
  have v := mem_powerset.mp g
  have m := large_row t.none a v y
  refine Or.inr (Or.inl ⟨m.trans (card_le_card v),n,X,v,m,?_⟩)
  refine (eq_of_subset_of_card_le (insert_subset_iff.mpr
    ⟨t.zero,singleton_subset_iff.mpr b⟩) ?_).symm
  rw [card_pair y.symm]
  exact t.lowCount n

end Frankl.EndpointFC
