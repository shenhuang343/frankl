module

public import Frankl.SignedParts

/-!
# The three terms in the slack on the target pair
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {a b l : α}

def canAdd (H : CubeFamily α) (U : Finset α) := ∀ X ∈ H, X ∪ U ∈ H

lemma cut_count (c : canAdd H U) : #(UniversalFC.drop H U) = #(H.filter (U ⊆ ·)) := by
  have e : UniversalFC.drop H U = (H.filter (U ⊆ ·)).image (· \ U) := by
    refine Subset.antisymm ?_ (image_mono (· \ U) (filter_subset ..))
    intro X x
    obtain ⟨Z,z,rfl⟩ := mem_image.mp x
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨c _ z,subset_union_right⟩,by simp⟩
  rw [e,card_image_of_injOn]
  intro X x Y y u
  change X \ U = Y \ U at u
  exact (sdiff_union_of_subset (mem_filter.mp x).2).symm.trans (by
    rw [u,sdiff_union_of_subset (mem_filter.mp y).2])

lemma cut_slack (c : canAdd H {i,j}) :
    bias H i + bias H j = 2*((#(UniversalFC.drop H {i,j}):ℤ)-#(absent H {i,j})) := by
  rw [cut_count c,full_cols,empty_cols]
  have s : DenseFC.col H i ∪ DenseFC.col H j ⊆ H :=
    union_subset (filter_subset ..) (filter_subset ..)
  have b := card_union_add_card_inter (DenseFC.col H i) (DenseFC.col H j)
  have e := card_sdiff_add_card_eq_card s
  unfold DenseFC.col at *
  unfold bias
  omega

lemma cut_nat (c : canAdd H {i,j}) :
    ∃ w : ℕ, bias H i + bias H j = 2*(w:ℤ) := by
  have s := card_le_card (absent_sub H {i,j})
  exact ⟨#(UniversalFC.drop H {i,j}) - #(absent H {i,j}),by rw [cut_slack c,Int.natCast_sub s]⟩

lemma cut_tight (c : canAdd H {i,j}) (u : bias H i + bias H j = 0) : SwapBlock H {i,j} := by
  rw [cut_slack c] at u
  have k := eq_of_subset_of_card_le (absent_sub H {i,j}) (by omega)
  intro X x
  have y : X \ {i,j} ∈ UniversalFC.drop H {i,j} := mem_image_of_mem _ x
  rw [← k] at y
  exact ⟨c _ x,(mem_filter.mp y).1⟩

lemma three_slacks (p : canAdd H {i,j}) (a : canAdd A {i,j}) (b : canAdd B {i,j})
    (e : 2*bias H i + (bias A i + bias B i) = 2)
    (f : 2*bias H j + (bias A j + bias B j) = 0) :
    SwapBlock H {i,j} ∧
      ((bias A i + bias A j = 2 ∧ SwapBlock B {i,j}) ∨
       (bias B i + bias B j = 2 ∧ SwapBlock A {i,j})) := by
  obtain ⟨_,h⟩ := cut_nat p
  obtain ⟨_,u⟩ := cut_nat a
  obtain ⟨_,v⟩ := cut_nat b
  refine ⟨cut_tight p (by omega),?_⟩
  by_cases w : bias A i + bias A j = 2
  · exact Or.inl ⟨w,cut_tight b (by omega)⟩
  exact Or.inr ⟨by omega,cut_tight a (by omega)⟩


end Frankl.SharpRay
