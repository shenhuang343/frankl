module

public import Frankl.FullTop

/-!
# Separating the two split states of a balanced pair
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {a b l : α}

def side (H : CubeFamily α) (a b : α) :=
  (Mixed H a b).image (· \ ({a,b} : Finset α))

lemma peel (x : a ∈ X) (y : b ∉ X) : insert a (X \ {a,b}) = X := by
  ext
  simp only [mem_insert,mem_sdiff,mem_singleton]
  grind

lemma side_inj (H : CubeFamily α) (a b : α) :
    Set.InjOn (· \ ({a,b} : Finset α)) (↑(Mixed H a b) : Set (Finset α)) := by
  intro X x Y y e
  obtain ⟨_,f,g⟩ := mixed_member.mp x
  obtain ⟨_,u,v⟩ := mixed_member.mp y
  exact (peel f g).symm.trans ((congrArg (insert a) e).trans (peel u v))

lemma side_size (H : CubeFamily α) (a b : α) : #(side H a b) = #(Mixed H a b) :=
  card_image_of_injOn (side_inj H a b)

lemma side_sub (t : SwapBlock H {a,b}) : side H a b ⊆ absent H {a,b} := by
  intro X x
  obtain ⟨Y,y,rfl⟩ := mem_image.mp x
  exact t.disjoint (mixed_member.mp y).1

lemma side_stable (c : Joined H) (t : SwapBlock H {a,b}) :
    Stable (absent H {a,b}) (side H a b) := by
  have u (X) (x : X ∈ side H a b) (Y) (y : Y ∈ absent H {a,b}) :
      X ∪ Y ∈ side H a b := by
    obtain ⟨Z,z,rfl⟩ := mem_image.mp x
    obtain ⟨v,w,n⟩ := mixed_member.mp z
    obtain ⟨l,d⟩ := mem_filter.mp y
    have f : b ∉ Y := disjoint_left.mp d.symm (mem_insert_of_mem (mem_singleton_self _))
    exact mem_image.mpr ⟨_,mixed_member.mpr
      ⟨c _ v _ l,mem_union_left _ w,by simp [n,f]⟩,
      by rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint d]⟩
  exact ⟨fun _ x _ y => u _ x _ (side_sub t y),u⟩

lemma side_bias (H : CubeFamily α) (v : l ∉ ({a,b} : Finset α)) :
    bias (side H a b) l = bias (Mixed H a b) l := by
  have f : (side H a b).filter (l ∈ ·) =
      ((Mixed H a b).filter (l ∈ ·)).image (· \ ({a,b} : Finset α)) := by
    ext X
    simp only [side,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨Y,y,rfl⟩,s⟩
      exact ⟨Y,⟨y,(mem_sdiff.mp s).1⟩,rfl⟩
    rintro ⟨Y,⟨y,s⟩,rfl⟩
    exact ⟨⟨_,y,rfl⟩,mem_sdiff.mpr ⟨s,v⟩⟩
  rw [bias,f,side_size,card_image_of_injOn,bias]
  exact (side_inj H a b).mono (fun _ x => (mem_filter.mp x).1)



def same (H : CubeFamily α) (a b : α) := H \ (Mixed H a b ∪ Mixed H b a)

lemma mem_same : X ∈ same H a b ↔ X ∈ H ∧ (a ∈ X ↔ b ∈ X) := by
  simp only [same,mem_sdiff,mem_union,mixed_member]
  tauto

lemma mixed_apart (H : CubeFamily α) (a b : α) : Disjoint (Mixed H a b) (Mixed H b a) :=
  disjoint_left.mpr fun _ x y => (mixed_member.mp x).2.2 (mixed_member.mp y).2.1

lemma same_parts (t : SwapBlock H {a,b}) :
    #(same H a b) = 2*#(absent H {a,b}) ∧
    ∀ l ∉ ({a,b} : Finset α), bias (same H a b) l = 2*bias (absent H {a,b}) l := by
  have m : SwapBlock (same H a b) {a,b} := by
    intro X x
    obtain ⟨u,v⟩ := t _ (mem_same.mp x).1
    exact ⟨mem_same.mpr ⟨u,by simp⟩,mem_same.mpr ⟨v,by simp⟩⟩
  have g (X) (x : X ∈ same H a b) : Disjoint X ({a,b} : Finset α) ∨ ({a,b} : Finset α) ⊆ X := by
    have := (mem_same.mp x).2
    simp only [disjoint_insert_right,disjoint_singleton_right,insert_subset_iff,singleton_subset_iff]
    tauto
  have p : absent (same H a b) {a,b} = absent H {a,b} := by
    ext X
    simp only [absent,mem_filter,mem_same,disjoint_insert_right,disjoint_singleton_right]
    tauto
  rw [← p]
  exact m.parts ⟨_,mem_insert_self ..⟩ g

lemma partition_eq (H : CubeFamily α) (a b : α) :
    same H a b ∪ (Mixed H a b ∪ Mixed H b a) = H :=
  sdiff_union_of_subset (union_subset (filter_subset ..) (filter_subset ..))

lemma partition_size (t : SwapBlock H {a,b}) :
    #H = 2*#(absent H {a,b}) + (#(side H a b)+#(side H b a)) := by
  rw [← (same_parts t).1,side_size,side_size,← card_union_of_disjoint (mixed_apart H a b),
    ← card_union_of_disjoint (show Disjoint (same H a b) (Mixed H a b ∪ Mixed H b a)
      from disjoint_sdiff.symm),partition_eq]

lemma partition_bias (t : SwapBlock H {a,b}) (v : l ∉ ({a,b} : Finset α)) :
    bias H l = 2*bias (absent H {a,b}) l + (bias (side H a b) l + bias (side H b a) l) := by
  have u : l ∉ ({b,a} : Finset α) := by rwa [pair_comm]
  rw [← (same_parts t).2 l v,side_bias H v,side_bias H u,← bias_union (mixed_apart H a b),
    ← bias_union (show Disjoint (same H a b) (Mixed H a b ∪ Mixed H b a)
      from disjoint_sdiff.symm),partition_eq]


end Frankl.SharpRay
