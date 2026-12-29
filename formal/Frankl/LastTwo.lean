module

public import Frankl.CountingSlices

/-!
# The only two rows outside a common four-row layer
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma cut_down (c : canAdd A U) (d : Disjoint Z U) : canAdd (A \ layerAt U Z) U := by
  intro X x
  obtain ⟨v,w⟩ := mem_sdiff.mp x
  refine mem_sdiff.mpr ⟨c _ v,?_⟩
  rw [layer_at d,union_sdiff_distrib,sdiff_self,sup_bot_eq]
  exact mt (layer_at d).mpr w

lemma size_two_shape (u : #A = 2) (g : bias A i + bias A j = 2)
    (c : canAdd A {i,j}) :
    ∃ X, ¬ intact X {i,j} ∧ A = {X,X ∪ {i,j}} := by
  have t : ∃ X ∈ A, ¬ intact X {i,j} := by
    by_contra n
    have k : A.filter (i ∈ ·) = A.filter (j ∈ ·) := by
      ext X
      simp only [mem_filter]
      by_cases x : X ∈ A
      · have h : intact X {i,j} := by_contra fun a => n ⟨X,x,a⟩
        simp only [intact,disjoint_insert_right,disjoint_singleton_right,
          insert_subset_iff,singleton_subset_iff] at h
        tauto
      tauto
    unfold bias at g
    rw [k] at g
    omega
  obtain ⟨X,x,e⟩ := t
  have f : X ≠ X ∪ {i,j} := fun w => e (Or.inr (w.symm ▸ subset_union_right))
  have v := insert_subset_iff.mpr ⟨x,singleton_subset_iff.mpr (c _ x)⟩
  exact ⟨X,e,(eq_of_subset_of_card_le v ((card_pair f).symm ▸ u.le)).symm⟩

lemma missing_two (u : ¬ intact X {i,j}) :
    X \ {i,j} ∉ ({X,X ∪ {i,j}} : CubeFamily α) := by
  intro x
  rcases mem_insert.mp x with w|w
  · exact u (Or.inl (sdiff_eq_self_iff_disjoint.mp w))
  have a : i ∈ X \ {i,j} := by rw [mem_singleton.mp w];simp
  exact (mem_sdiff.mp a).2 (mem_insert_self ..)

lemma Pieces.include_three (p : Pieces K A B i j)
    (x : X ∈ A) (n : X ∉ B) :
    insert (X \ {i,j}) ({X,X ∪ {i,j}} : CubeFamily α) ⊆ middle K B i j := by
  obtain ⟨v,w⟩ := p.mid_swap x n
  have r : X ∉ ({∅,{i,j}} : CubeFamily α) := by
    intro y
    apply p.extA X x
    rcases mem_insert.mp y with e|e
    · rw [e];exact empty_subset _
    rw [mem_singleton.mp e]
  exact insert_subset_iff.mpr ⟨v,insert_subset_iff.mpr
    ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨p.small x,n⟩,r⟩,singleton_subset_iff.mpr w⟩⟩


end Frankl.SharpRay
