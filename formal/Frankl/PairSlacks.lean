module

public import Frankl.SectionDifferences

/-!
# The difference between full and empty traces on one block
-/

@[expose] public section
namespace Frankl.UniversalFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC DenseFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def absent (H : CubeFamily α) (T : Finset α) := H.filter (fun X => Disjoint X T)

def drop (H : CubeFamily α) (T : Finset α) := H.image (· \ T)

lemma absent_sub (H : CubeFamily α) (T : Finset α) : absent H T ⊆ drop H T := by
  intro X x
  obtain ⟨y,d⟩ := mem_filter.mp x
  exact mem_image.mpr ⟨_,y,sdiff_eq_self_of_disjoint d⟩

lemma drop_card (c : Joined H) (t : U ∈ H) :
    #(drop H U) = #(H.filter (U ⊆ ·)) := by
  have e : drop H U = (H.filter (U ⊆ ·)).image (· \ U) := by
    refine Subset.antisymm ?_ (image_mono (· \ U) (filter_subset ..))
    intro X x
    obtain ⟨Z,z,rfl⟩ := mem_image.mp x
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨c _ z _ t,subset_union_right⟩,by simp⟩
  rw [e,card_image_of_injOn]
  intro X x Y y a
  change X \ U = Y \ U at a
  exact (sdiff_union_of_subset (mem_filter.mp x).2).symm.trans (by
    rw [a,sdiff_union_of_subset (mem_filter.mp y).2])

lemma full_cols (H : CubeFamily α) (i j : α) :
    H.filter (({i,j} : Finset α) ⊆ ·) = DenseFC.col H i ∩ DenseFC.col H j := by
  ext
  simp only [DenseFC.col,mem_inter,mem_filter,insert_subset_iff,singleton_subset_iff]
  tauto

lemma empty_cols (H : CubeFamily α) (i j : α) :
    absent H {i,j} = H \ (DenseFC.col H i ∪ DenseFC.col H j) := by
  ext
  simp only [absent,DenseFC.col,mem_filter,mem_sdiff,mem_union,
    disjoint_insert_right,disjoint_singleton_right]
  tauto

theorem slack_eq (c : Joined H) (t : ({i,j} : Finset α) ∈ H) :
    bias H i + bias H j = 2*((#(drop H {i,j}) - #(absent H {i,j}):ℕ):ℤ) := by
  have a := card_le_card (absent_sub H {i,j})
  rw [Int.natCast_sub a,drop_card c t,full_cols,empty_cols]
  have s : DenseFC.col H i ∪ DenseFC.col H j ⊆ H :=
    union_subset (filter_subset ..) (filter_subset ..)
  have b := card_union_add_card_inter (DenseFC.col H i) (DenseFC.col H j)
  have e := card_sdiff_add_card_eq_card s
  unfold DenseFC.col at *
  unfold bias
  omega

lemma slack_nonneg (c : Joined H) (t : ({i,j} : Finset α) ∈ H) :
    0 ≤ bias H i + bias H j := by
  rw [slack_eq c t]
  positivity

lemma toggle_if_tight (c : Joined H) (f : P ⊆ H)
    (u : ∀ i ∈ U, ∀ j, Mate P i j → bias H i + bias H j = 0) : Toggle P U H := by
  refine ⟨c,fun i hi j m X x => ⟨c _ x _ (f m.1),?_⟩⟩
  have a := u i hi j m
  rw [slack_eq c (f m.1)] at a
  have e := eq_of_subset_of_card_le (absent_sub H ({i,j} : Finset α)) (by omega)
  have y : X \ {i,j} ∈ drop H {i,j} := mem_image_of_mem _ x
  rw [← e] at y
  exact (mem_filter.mp y).1



lemma Toggle.absent_side (t : Toggle P U H) (p : Paired P U) (d : Disjoint U W) :
    Toggle P U (absent H W) := by
  refine ⟨?_,?_⟩
  · intro X x Y y
    obtain ⟨u,g⟩ := mem_filter.mp x
    obtain ⟨v,k⟩ := mem_filter.mp y
    exact mem_filter.mpr ⟨t.closed X u Y v,disjoint_union_left.mpr ⟨g,k⟩⟩
  intro i hi j m X x
  obtain ⟨u,g⟩ := mem_filter.mp x
  obtain ⟨v,w⟩ := t.move i hi j m X u
  exact ⟨mem_filter.mpr ⟨v,disjoint_union_left.mpr ⟨g,d.mono_left (both_in p hi m)⟩⟩,
    mem_filter.mpr ⟨w,g.mono_left sdiff_subset⟩⟩

lemma Toggle.drop_side (t : Toggle P U H) (p : Paired P U) (d : Disjoint U W) :
    Toggle P U (drop H W) := by
  refine ⟨?_,?_⟩
  · intro X x Y y
    obtain ⟨M,u,rfl⟩ := mem_image.mp x
    obtain ⟨N,v,rfl⟩ := mem_image.mp y
    exact mem_image.mpr ⟨_,t.closed M u N v,union_sdiff_distrib ..⟩
  intro i hi j m X x
  obtain ⟨M,u,rfl⟩ := mem_image.mp x
  obtain ⟨v,w⟩ := t.move i hi j m M u
  exact ⟨mem_image.mpr ⟨_,v,by rw [union_sdiff_distrib,
    sdiff_eq_self_of_disjoint (d.mono_left (both_in p hi m))]⟩,
    mem_image.mpr ⟨_,w,by rw [sdiff_sdiff_left,union_comm,sdiff_sdiff_left]⟩⟩


end Frankl.UniversalFC
