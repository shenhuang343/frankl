module

public import Frankl.ThreePieces

/-!
# Counting the four rows over a single outside trace
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def layerAt (U Z : Finset α) : CubeFamily α := box {Z} U.powerset

lemma layer_at (d : Disjoint Z U) : X ∈ layerAt U Z ↔ X \ U = Z := by
  constructor
  · intro x
    obtain ⟨Y,y,M,m,rfl⟩ := box_elim x
    rw [mem_singleton.mp y,union_sdiff_distrib,sdiff_eq_self_of_disjoint d,
      sdiff_eq_empty_iff_subset.mpr (mem_powerset.mp m),union_empty]
  intro e
  have g := box_intro (mem_singleton_self Z)
    (mem_powerset.mpr (inter_subset_right (s₁:=X) (s₂:=U)))
  rw [← e] at g
  rw [sdiff_union_inter,e] at g
  exact g

lemma layer_count (d : Disjoint Z U) : #(layerAt U Z) = 2^#U := by
  rw [layerAt,box_card d (singleton_subset_iff.mpr (mem_powerset.mpr Subset.rfl)) Subset.rfl,
    card_singleton,one_mul,card_powerset]

lemma layer_zero (d : Disjoint Z U) (v : i ∈ U) : bias (layerAt U Z) i = 0 := by
  rw [layerAt,box_bias_right d (singleton_subset_iff.mpr (mem_powerset.mpr Subset.rfl))
    Subset.rfl v,cube_zero v,mul_zero]

lemma SwapBlock.sdiff (t : SwapBlock K U) (d : Disjoint Z U) :
    SwapBlock (K \ layerAt U Z) U := by
  intro X x
  obtain ⟨v,w⟩ := mem_sdiff.mp x
  have n := mt (layer_at d).mpr w
  refine ⟨mem_sdiff.mpr ⟨(t _ v).1,?_⟩,mem_sdiff.mpr ⟨(t _ v).2,?_⟩⟩
  · rwa [layer_at d,union_sdiff_distrib,sdiff_self,sup_bot_eq]
  rwa [layer_at d,sdiff_sdiff_left,union_self]

lemma bias_sub (u : A ⊆ H) (i : α) : bias H i = bias A i + bias (H \ A) i := by
  rw [← bias_union disjoint_sdiff,union_sdiff_of_subset u]

lemma block_chunk (u : U.Nonempty) (s : SwapBlock K U) (x : X ∈ K) :
    ({X \ U,X ∪ U} : CubeFamily α) ⊆ K ∧ #( {X \ U,X ∪ U} : CubeFamily α) = 2 := by
  obtain ⟨l,g⟩ := u
  refine ⟨insert_subset_iff.mpr ⟨(s _ x).2,singleton_subset_iff.mpr (s _ x).1⟩,card_pair ?_⟩
  intro e
  have v : l ∈ X ∪ U := mem_union_right _ g
  rw [← e] at v
  exact (mem_sdiff.mp v).2 g



lemma SwapBlock.at_least (s : SwapBlock K U) (u : U.Nonempty) (k : K.Nonempty) : 2 ≤ #K := by
  obtain ⟨_,x⟩ := k
  obtain ⟨p,q⟩ := block_chunk u s x
  exact q.symm.le.trans (card_le_card p)

lemma SwapBlock.two (s : SwapBlock K U) (u : U.Nonempty) (k : #K = 2) (a : i ∈ U) :
    bias K i = 0 := by
  obtain ⟨X,x⟩ := card_pos.mp (show 0 < #K by omega)
  obtain ⟨p,q⟩ := block_chunk u s x
  have e := eq_of_subset_of_card_le p (by omega)
  have g : K.filter (i ∈ ·) = {X ∪ U} := by
    ext
    rw [← e]
    simp only [mem_filter,mem_insert,mem_singleton]
    have t : i ∉ X \ U := fun b => (mem_sdiff.mp b).2 a
    have w : i ∈ X ∪ U := mem_union_right _ a
    grind
  rw [bias,g,k,card_singleton]
  norm_num

lemma SwapBlock.intact_at_two (s : SwapBlock K U) (u : U.Nonempty)
    (k : #K = 2) (x : X ∈ K) : intact X U := by
  obtain ⟨p,q⟩ := block_chunk u s x
  have e := eq_of_subset_of_card_le p (by omega)
  rw [← e] at x
  rcases mem_insert.mp x with f|f
  · exact Or.inl (f.symm ▸ disjoint_sdiff.symm)
  have g := mem_singleton.mp f
  exact Or.inr (g.symm ▸ subset_union_right)


end Frankl.SharpRay
