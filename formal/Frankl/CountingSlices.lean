module

public import Frankl.CommonFour

/-!
# At least six rows in each split projection
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma no_gap (t : SwapBlock H {i,j}) : bias H i + bias H j = 0 := by
  have h : canAdd H {i,j} := fun _ x => (t _ x).1
  have u : UniversalFC.drop H {i,j} = absent H {i,j} := by
    refine Subset.antisymm ?_ (absent_sub ..)
    intro Z z
    obtain ⟨X,x,rfl⟩ := mem_image.mp z
    exact t.disjoint x
  rw [cut_slack h,u,sub_self,mul_zero]

lemma Pieces.diff (p : Pieces K A B i j) : A ≠ B := by
  intro e
  have t := p.gap
  rw [e,no_gap p.secondSwap] at t
  norm_num at t

lemma Pieces.six (p : Pieces K A B i j) : 6 ≤ #B := by
  let U := ({i,j} : Finset α)
  let F := layerAt U (outside K U)
  have n : (B \ F).Nonempty := by
    by_contra u
    have b := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp u)
    exact p.diff (eq_of_subset_of_card_le (b.trans p.fourA) p.equal.le).symm
  have t := p.secondSwap.sdiff (outside_disjoint K U)
  have e := t.at_least (show U.Nonempty from ⟨i,mem_insert_self ..⟩) n
  rw [card_sdiff_of_subset p.fourB,layer_pair_size p.ne] at e
  omega

lemma Pieces.rest (p : Pieces K A B i j) : SwapBlock (K \ B) {i,j} := by
  intro X x
  obtain ⟨f,g⟩ := mem_sdiff.mp x
  have v : X \ {i,j} ∉ B := fun t => g (by
    have m := p.other.2 _ t X f
    rwa [union_eq_right.mpr sdiff_subset] at m)
  refine ⟨mem_sdiff.mpr ⟨(p.coreSwap _ f).1,fun y => v ?_⟩,
    mem_sdiff.mpr ⟨(p.coreSwap _ f).2,v⟩⟩
  simpa only [union_sdiff_distrib,sdiff_self,sup_bot_eq] using (p.secondSwap _ y).2

lemma Pieces.inner (p : Pieces K A B i j) :
    ({∅,{i,j}} : CubeFamily α) ⊆ K \ B := by
  have e : ∅ ∉ B := fun x => p.extB _ x (empty_subset _)
  have t : ({i,j} : Finset α) ∉ B := fun x => p.extB _ x Subset.rfl
  exact insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨p.empty,e⟩,
    singleton_subset_iff.mpr (mem_sdiff.mpr ⟨p.pair,t⟩)⟩

abbrev middle (K B : CubeFamily α) (i j : α) := (K \ B) \ {∅,{i,j}}

lemma Pieces.mid_card (p : Pieces K A B i j) :
    #(middle K B i j) + #B + 2 = #K := by
  have g := card_sdiff_add_card_eq_card p.inner
  have f := card_sdiff_add_card_eq_card p.large
  have d : (∅ : Finset α) ≠ {i,j} := by simp
  rw [card_pair d] at g
  unfold middle
  omega

lemma Pieces.mid_swap (p : Pieces K A B i j) (x : X ∈ A) (n : X ∉ B) :
    X \ {i,j} ∈ middle K B i j ∧ X ∪ {i,j} ∈ middle K B i j := by
  have t := p.extA X x
  have k := p.rest _ (mem_sdiff.mpr ⟨p.small x,n⟩)
  have v : X \ {i,j} ≠ ∅ := mt sdiff_eq_empty_iff_subset.mp t
  have w : X \ {i,j} ≠ ({i,j} : Finset α) := by
    intro e
    have u : i ∈ X \ {i,j} := by rw [e];simp
    exact (mem_sdiff.mp u).2 (mem_insert_self ..)
  have u : X ∪ {i,j} ≠ ({i,j} : Finset α) := mt union_eq_right.mp t
  exact ⟨mem_sdiff.mpr ⟨k.2,by simp [v,w]⟩,mem_sdiff.mpr ⟨k.1,by
    have o : X ∪ {i,j} ≠ ∅ := by simp
    simp only [mem_insert,mem_singleton,o,u,or_self,not_false_eq_true]⟩⟩



lemma Pieces.extra (p : Pieces K A B i j) : #B + 4 ≤ #K := by
  obtain ⟨X,x,n⟩ := not_subset.mp (show ¬ A ⊆ B from
    fun v => p.diff (eq_of_subset_of_card_le v p.equal.ge))
  obtain ⟨u,v⟩ := p.mid_swap x n
  have k := card_le_card (insert_subset_iff.mpr ⟨u,singleton_subset_iff.mpr v⟩)
  have s := (block_chunk (show ({i,j} : Finset α).Nonempty from ⟨i,mem_insert_self ..⟩)
    p.coreSwap (p.small x)).2
  have := p.mid_card
  omega

lemma Pieces.mid_bias (p : Pieces K A B i j) :
    bias K j = bias B j + bias (middle K B i j) j := by
  rw [bias_sub p.large,bias_sub p.inner,binary_bias (mem_insert_of_mem (mem_singleton_self j)),
    zero_add]


end Frankl.SharpRay
