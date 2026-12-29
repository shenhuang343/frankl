module

public import Frankl.UniversalSharp

/-!
# Switching an entire pair in every row
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def SwapBlock (H : CubeFamily α) (U : Finset α) : Prop :=
  ∀ X ∈ H, X ∪ U ∈ H ∧ X \ U ∈ H

def Mixed (H : CubeFamily α) (i j : α) :=
  H.filter (fun X => i ∈ X ∧ j ∉ X)

lemma swap_block (c : Joined H) (t : ({i,j} : Finset α) ∈ H)
    (a : bias H i + bias H j = 0) : SwapBlock H {i,j} := by
  rw [slack_eq c t] at a
  have e := eq_of_subset_of_card_le (absent_sub H ({i,j} : Finset α)) (by omega)
  intro X x
  have y : X \ {i,j} ∈ UniversalFC.drop H {i,j} := mem_image_of_mem _ x
  rw [← e] at y
  exact ⟨c _ x _ t,(mem_filter.mp y).1⟩

lemma mixed_formula (H : CubeFamily α) (i j : α) :
    bias H i - bias H j = 2*((#(Mixed H i j):ℤ)-#(Mixed H j i)) := by
  have sub (r s : α) : Mixed H r s = DenseFC.col H r \ DenseFC.col H s := by
    ext
    simp only [Mixed,DenseFC.col,mem_sdiff,mem_filter]
    tauto
  have a := card_sdiff_add_card_inter (DenseFC.col H i) (DenseFC.col H j)
  have b := card_sdiff_add_card_inter (DenseFC.col H j) (DenseFC.col H i)
  rw [inter_comm] at b
  rw [sub,sub]
  unfold DenseFC.col at *
  unfold bias
  omega

lemma mixed_equal (a : bias H i = bias H j) : #(Mixed H i j) = #(Mixed H j i) := by
  have := mixed_formula H i j
  omega

lemma mixed_pos (a : bias H i = bias H j) (b : (Mixed H i j).Nonempty) :
    (Mixed H j i).Nonempty := by
  rw [← card_pos,← mixed_equal a]
  exact card_pos.mpr b

lemma mixed_member : X ∈ Mixed H i j ↔ X ∈ H ∧ i ∈ X ∧ j ∉ X := mem_filter

lemma SwapBlock.disjoint (t : SwapBlock H U) (x : X ∈ H) : X \ U ∈ absent H U :=
  mem_filter.mpr ⟨(t _ x).2,disjoint_sdiff.symm⟩

lemma no_split (b : (Mixed H i j) = ∅) (a : bias H i = bias H j)
    (x : X ∈ H) : Disjoint X ({i,j} : Finset α) ∨ ({i,j} : Finset α) ⊆ X := by
  have e : Mixed H j i = ∅ := by rw [← card_eq_zero,← mixed_equal a,b,card_empty]
  have t : i ∈ X ↔ j ∈ X := by
    constructor
    · intro u
      by_contra n
      have := mixed_member.mpr ⟨x,u,n⟩
      simp [b] at this
    intro u
    by_contra n
    have := mixed_member.mpr ⟨x,u,n⟩
    simp [e] at this
  simp only [disjoint_insert_right,disjoint_singleton_right,insert_subset_iff,singleton_subset_iff,t]
  tauto



lemma SwapBlock.factorize (t : SwapBlock H U)
    (a : ∀ X ∈ H, Disjoint X U ∨ U ⊆ X) : H = box (absent H U) {∅,U} := by
  apply Subset.antisymm
  · intro X x
    rcases a X x with d|g
    · simpa using box_intro (show X ∈ absent H U from mem_filter.mpr ⟨x,d⟩)
        (show ∅ ∈ ({∅,U} : CubeFamily α) by simp)
    have b := box_intro (t.disjoint x) (show U ∈ ({∅,U} : CubeFamily α) by simp)
    rwa [sdiff_union_of_subset g] at b
  intro X x
  obtain ⟨Y,y,Z,z,rfl⟩ := box_elim x
  have u := (mem_filter.mp y).1
  rcases mem_insert.mp z with w|w
  · simpa [w] using u
  rw [mem_singleton.mp w]
  exact (t _ u).1

lemma SwapBlock.parts (t : SwapBlock H U) (u : U.Nonempty)
    (a : ∀ X ∈ H, Disjoint X U ∨ U ⊆ X) :
    #H = 2*#(absent H U) ∧ ∀ i ∉ U, bias H i = 2*bias (absent H U) i := by
  let J := H.biUnion id \ U
  have f : absent H U ⊆ J.powerset := by
    intro X x
    obtain ⟨y,d⟩ := mem_filter.mp x
    exact mem_powerset.mpr fun l v =>
      mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨X,y,v⟩,disjoint_left.mp d v⟩
  have d : Disjoint J U := disjoint_sdiff.symm
  have g : ({∅,U} : CubeFamily α) ⊆ U.powerset := by simp [insert_subset_iff]
  have q := card_pair (Ne.symm u.ne_empty)
  have e := t.factorize a
  refine ⟨?_,fun i hi => ?_⟩
  · exact (congrArg card e).trans (by rw [box_card d f g,q,mul_comm])
  have b := f.trans (powerset_mono.mpr (subset_insert i J))
  have s : Disjoint (insert i J) U := disjoint_insert_left.mpr ⟨hi,d⟩
  exact (congrArg (fun F => bias F i) e).trans (by
    rw [box_bias s b g (mem_insert_self ..),q];norm_num)


end Frankl.SharpRay
