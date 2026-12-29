module

public import Frankl.TripleCompare

/-!
# Using rows avoiding two columns twice in a third upper closure
-/

@[expose] public section
namespace Frankl.TripleFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {k : α}

lemma cross_iff (p : P ⊆ V.powerset) :
    X ∈ cross V P i j ↔ X ∈ P ∧ i ∈ X ∧ j ∉ X := by
  constructor
  · intro x
    obtain ⟨a,b⟩ := mem_inter.mp x
    exact ⟨(mem_filter.mp a).1,(mem_filter.mp a).2,off (notMem_erase _ _)
      (A:=(V.erase j).powerset) Subset.rfl b⟩
  rintro ⟨x,y,z⟩
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨x,y⟩,mem_powerset.mpr
    fun _ v => mem_erase.mpr ⟨fun e => z (e ▸ v),mem_powerset.mp (p x) v⟩⟩

def twiceOut (V : Finset α) (P : CubeFamily α) (i j k : α) :=
  col (P ∩ ((V.erase i).erase j).powerset) k

lemma split_three (p : P ⊆ V.powerset) (i j k : α) :
    #P = #(P ∩ (((V.erase i).erase j).erase k).powerset) + #(twiceOut V P i j k)
      + #(cross V P j i) + #(col P i) := by
  have a := two_rows p j i
  rw [erase_right_comm] at a
  have b := col_size (P:=P ∩ ((V.erase i).erase j).powerset) inter_subset_right k
  rw [inter_assoc,inter_eq_right.mpr (powerset_mono.mpr (erase_subset ..))] at b
  unfold twiceOut
  omega

lemma double_insert (jV : j ∈ V.erase i) (x : X ∈ twiceOut V P i j k) :
    X ∈ coverAt V P k ∩ (V.erase i).powerset ∧
    insert j X ∈ coverAt V P k ∩ (V.erase i).powerset := by
  obtain ⟨v,w⟩ := mem_filter.mp x
  obtain ⟨u,t⟩ := mem_inter.mp v
  have b := (mem_powerset.mp t).trans (erase_subset ..)
  have a := b.trans (erase_subset ..)
  have e := insert_subset_iff.mpr ⟨jV,b⟩
  exact ⟨mem_inter.mpr ⟨mem_coverAt.mpr ⟨a,X,u,w,Subset.rfl⟩,mem_powerset.mpr b⟩,
    mem_inter.mpr ⟨mem_coverAt.mpr ⟨e.trans (erase_subset ..),X,u,w,subset_insert ..⟩,
      mem_powerset.mpr e⟩⟩

lemma doubled (jV : j ∈ V.erase i) (P : CubeFamily α) (k : α) :
    2*#(twiceOut V P i j k) ≤ #(coverAt V P k ∩ (V.erase i).powerset) := by
  let B := twiceOut V P i j k
  have a : B ⊆ ((V.erase i).erase j).powerset := (filter_subset ..).trans inter_subset_right
  have b : stack j B B ⊆ coverAt V P k ∩ (V.erase i).powerset := by
    intro X x
    rcases mem_union.mp x with y|y
    · exact (double_insert jV y).1
    obtain ⟨_,v,rfl⟩ := mem_image.mp y
    exact (double_insert jV v).2
  have q := card_le_card b
  rw [stack_size (notMem_erase _ _) a a] at q
  rw [two_mul]
  exact q

lemma overlap_size (p : P ⊆ V.powerset) (i k : α) :
    #(col P i) ≤ #(cross V P i k) + #(col (coverAt V P k) i) := by
  have b : col P i ⊆ cross V P i k ∪ col (coverAt V P k) i := by
    intro X x
    obtain ⟨v,w⟩ := mem_filter.mp x
    by_cases y : k ∈ X
    · exact mem_union_right _ (mem_filter.mpr ⟨coverAt_sub p k (mem_filter.mpr ⟨v,y⟩),w⟩)
    exact mem_union_left _ ((cross_iff p).mpr ⟨v,w,y⟩)
  exact (card_le_card b).trans (card_union_le ..)

lemma combined_rows (p : P ⊆ V.powerset) (jV : j ∈ V.erase i) (k : α) :
    #(col P i)+2*#(twiceOut V P i j k) ≤ #(cross V P i k)+#(coverAt V P k) := by
  have b := doubled jV P k
  have c := overlap_size p i k
  have v := col_size (coverAt_fit V P k) i
  omega


end Frankl.TripleFC
