module

public import Frankl.SplitRigidity

/-!
# Equality fixes the sizes in the four-column decomposition
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma Pieces.zero_middle (p : Pieces K A B i j) (d : #(middle K B i j) = 2) :
    bias (middle K B i j) j = 0 := by
  obtain ⟨X,x,n⟩ := not_subset.mp (show ¬ A ⊆ B from
    fun v => p.diff (eq_of_subset_of_card_le v p.equal.ge))
  obtain ⟨u,v⟩ := p.mid_swap x n
  have f := insert_subset_iff.mpr ⟨u,singleton_subset_iff.mpr v⟩
  have k : j ∈ ({i,j} : Finset α) := mem_insert_of_mem (mem_singleton_self _)
  have g := (block_chunk ⟨j,k⟩ p.coreSwap (p.small x)).2
  have e := eq_of_subset_of_card_le f (g.symm ▸ d.le)
  have a : j ∉ X \ {i,j} := fun b => (mem_sdiff.mp b).2 k
  have b : j ∈ X ∪ {i,j} := mem_union_right _ k
  have y : (middle K B i j).filter (j ∈ ·) = {X ∪ {i,j}} := by
    ext
    rw [← e]
    simp only [mem_filter,mem_insert,mem_singleton]
    grind
  rw [bias,y,d,card_singleton]
  norm_num

lemma Pieces.close (p : Pieces K A B i j) :
    ∃ F : CubeFamily α, #F + #A + 2 = #K ∧ bias K j = bias A j + bias F j := by
  have e : ∅ ∉ A := fun x => p.extA _ x (empty_subset _)
  have t : ({i,j} : Finset α) ∉ A := fun x => p.extA _ x Subset.rfl
  have u : ({∅,{i,j}} : CubeFamily α) ⊆ K \ A :=
    insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨p.empty,e⟩,
      singleton_subset_iff.mpr (mem_sdiff.mpr ⟨p.pair,t⟩)⟩
  refine ⟨(K \ A) \ {∅,{i,j}},?_,(bias_sub p.small j).trans ?_⟩
  · have f := card_sdiff_add_card_eq_card u
    rw [card_pair (show (∅:Finset α) ≠ {i,j} by simp)] at f
    have g := card_sdiff_add_card_eq_card p.small
    omega
  rw [bias_sub u,binary_bias (mem_insert_of_mem (mem_singleton_self j)),zero_add]

theorem Pieces.rigidity (p : Pieces K A B i j) (v : #K + #B = 18) :
    #B = 6 ∧ #K = 12 := by
  have a := p.six
  have b := p.extra
  by_contra n
  have g := p.zero_middle (by have := p.mid_card;omega)
  have w := p.mid_bias
  have e := p.zero
  have y := p.equal
  obtain ⟨F,f,t⟩ := p.close
  have z := card_le_card (filter_subset (fun X => j ∈ X) F)
  unfold bias at e w g t
  omega


end Frankl.SharpRay
