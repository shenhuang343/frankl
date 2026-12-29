module

public import Frankl.RayEquality

/-!
# Two fresh columns are necessary even with no restriction on the row count
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma outside_size (H : CubeFamily α) (U : Finset α) :
    #H ≤ 2^(#U + #(outside H U)) := by
  have d := (outside_disjoint H U).symm
  have s : H ⊆ (U ∪ outside H U).powerset := by
    intro X x
    exact mem_powerset.mpr fun l t => mem_union.mpr (or_iff_not_imp_left.mpr fun v =>
      mem_sdiff.mpr ⟨support_in x t,v⟩)
  exact (card_le_card s).trans_eq (by rw [card_powerset,card_union_of_disjoint d])

lemma System.base_bias (h : System C H i j) :
    bias (H ∩ (board C i j).powerset) i = bias (H ∩ (board C i j).powerset) j := by
  have v : (H ∩ (board C i j).powerset).filter (i ∈ ·) =
      (H ∩ (board C i j).powerset).filter (j ∈ ·) := by
    ext X
    simp only [mem_filter]
    by_cases t : X ∈ H ∩ (board C i j).powerset
    · obtain ⟨x,u⟩ := mem_inter.mp t
      have r := h.inside X x (mem_powerset.mp u) _ (mem_insert_self ..)
      simp only [intact,disjoint_insert_right,disjoint_singleton_right,
        insert_subset_iff,singleton_subset_iff] at r
      tauto
    tauto
  rw [bias,bias,v]

lemma single_trace (h : UpperCube V H) (n : #(outside H V) = 1) :
    H \ (H ∩ V.powerset) = layerAt V (outside H V) := by
  have d := outside_disjoint H V
  ext X
  rw [layer_at d]
  constructor
  · intro x
    obtain ⟨v,w⟩ := mem_sdiff.mp x
    have u : ¬ X ⊆ V := fun a => w (mem_inter.mpr ⟨v,mem_powerset.mpr a⟩)
    have k : 0 < #(X \ V) :=
      card_pos.mpr (ne_empty_iff_nonempty.mp (mt sdiff_eq_empty_iff_subset.mp u))
    exact eq_of_subset_of_card_le (outside_max v _) (by omega)
  intro e
  have g := h (X ∩ V) inter_subset_right
  rw [← e,sdiff_union_inter] at g
  refine mem_sdiff.mpr ⟨g,fun x => ?_⟩
  have y := sdiff_eq_empty_iff_subset.mpr (mem_powerset.mp (mem_inter.mp x).2)
  rw [e] at y
  simp [y] at n

lemma Split.fresh (h : Split C H i j) : 2 ≤ #(outside H (board C i j)) := by
  have u := card_pos.mpr h.has_block
  by_contra n
  have y := card_pos.mpr h.outside_nonempty
  have e : #(outside H (board C i j)) = 1 := by omega
  by_cases q : #C = 1
  · have t := outside_size H (board C i j)
    rw [h.board_size,e,q] at t
    have w := h.bound
    rw [q] at w
    omega
  have a := single_trace (h.full (by omega)) e
  have d := outside_disjoint H (board C i j)
  have k := bias_sub (show H ∩ (board C i j).powerset ⊆ H from inter_subset_left) i
  have l := bias_sub (show H ∩ (board C i j).powerset ⊆ H from inter_subset_left) j
  have v : i ∈ board C i j := mem_union_left _ (mem_insert_self ..)
  have w : j ∈ board C i j := mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
  rw [a,layer_zero d v,h.base_bias,h.first] at k
  rw [a,layer_zero d w,h.second] at l
  have t : 0 < (2:ℤ)^#C := by positivity
  omega



lemma outside_removed (U : Finset α) :
    outside (absent H U) (board (C.erase U) i j) ⊆ outside H (board C i j) := by
  intro l v
  obtain ⟨w,n⟩ := mem_sdiff.mp v
  obtain ⟨X,x,z⟩ := support_mem.mp w
  obtain ⟨y,d⟩ := mem_filter.mp x
  refine mem_sdiff.mpr ⟨support_in y z,fun g => n ?_⟩
  rcases mem_union.mp g with t|t
  · exact mem_union_left _ t
  obtain ⟨Y,a,b⟩ := support_mem.mp t
  have k : Y ≠ U := fun e => disjoint_left.mp d z (e ▸ b)
  exact mem_union_right _ (support_mem.mpr ⟨Y,mem_erase.mpr ⟨k,a⟩,b⟩)

theorem System.fresh (h : System C H i j) : 2 ≤ #(outside H (board C i j)) := by
  induction C using Finset.strongInductionOn generalizing H with
  | _ C ih =>
    by_cases g : ∀ U ∈ C, separates H U
    · exact (Split.mk h g).fresh
    push Not at g
    obtain ⟨U,u,v⟩ := g
    exact (ih _ (erase_ssubset u) (h.remove u v)).trans (card_le_card (outside_removed U))

theorem sharp_both {e : Fin 6 ↪ α} (d : Disjoint (points e) (supportOf C))
    (p : Blocks C) (t : ∀ U ∈ C, ∃ a b, U = {a,b}) :
    (∀ H, ExactRay e C H → 9*#(baseUnion e C) ≤ #H ∧
      2 ≤ #(outside H (board (auxiliary e C) (e 0) (e 1)))) ∧
    ∃ H, ExactRay e C H ∧ #H = 9*#(baseUnion e C) ∧
      #(outside H (board (auxiliary e C) (e 0) (e 1))) = 2 := by
  obtain ⟨F,f,k,b⟩ := ninefold d p
  exact ⟨fun _ h => ⟨h.lower d p t,(h.system d p t).fresh⟩,
    F,f,k,b.antisymm (f.system d p t).fresh⟩


end Frankl.SharpRay
