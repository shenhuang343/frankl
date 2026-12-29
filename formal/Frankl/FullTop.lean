module

public import Frankl.UpperPartners

/-!
# A complete upper cube and the row bound for two or more auxiliary pairs
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma Split.first_states (h : Split C H i j) {l : α}
    (u : l ∈ ({i,j} : Finset α)) :
    outside H (board C i j) ∪ {l} ∈ H := by
  have f : ∃ X ∈ H, X ∩ {i,j} = {l} := by
    rcases mem_insert.mp u with t|t
    · obtain ⟨X,x⟩ := h.two_splits.1
      obtain ⟨g,p,q⟩ := mixed_member.mp x
      exact ⟨X,g,by ext k;simp only [mem_inter,mem_insert,mem_singleton];grind⟩
    obtain ⟨X,x⟩ := h.two_splits.2
    obtain ⟨g,p,q⟩ := mixed_member.mp x
    have := mem_singleton.mp t
    exact ⟨X,g,by ext k;simp only [mem_inter,mem_insert,mem_singleton];grind⟩
  obtain ⟨X,x,w⟩ := f
  have k := h.closed _ h.high_base _ (h.subtract (A:=C) Subset.rfl x)
  rwa [h.top_print,w,← union_assoc,union_eq_left.mpr (outside_max x _)] at k

lemma Split.outside_nonempty (h : Split C H i j) :
    (outside H (board C i j)).Nonempty := by
  by_contra u
  have x := h.first_states (mem_insert_self ..)
  rw [not_nonempty_iff_eq_empty.mp u,empty_union] at x
  have v := mem_insert_self i ({j} : Finset α)
  have a := h.inside _ x (singleton_subset_iff.mpr (mem_union_left _ v)) _
    (mem_insert_self ..)
  rcases a with a|a
  · exact disjoint_left.mp a (mem_singleton_self _) v
  exact h.diff.symm (mem_singleton.mp (a (mem_insert_of_mem (mem_singleton_self j))))

def UpperCube (V : Finset α) (H : CubeFamily α) :=
  ∀ X ⊆ V, outside H V ∪ X ∈ H

theorem Split.full (h : Split C H i j) (u : 2 ≤ #C) :
    UpperCube (board C i j) H := by
  intro X x
  apply join_top h.closed h.high_base _ x
  intro l t
  rcases mem_union.mp t with v|v
  · exact h.first_states v
  obtain ⟨U,r,k⟩ := support_mem.mp v
  exact h.one_state u r (singleton_subset_iff.mpr k)

lemma UpperCube.count (b : UpperCube V H) (n : (outside H V).Nonempty) :
    #(H ∩ V.powerset) + 2^#V ≤ #H := by
  let Z := outside H V
  have d := outside_disjoint H V
  have u : V.powerset.image (Z ∪ ·) ⊆ H := by
    intro X x
    obtain ⟨Y,y,rfl⟩ := mem_image.mp x
    exact b _ (mem_powerset.mp y)
  have e : Disjoint (H ∩ V.powerset) (V.powerset.image (Z ∪ ·)) := by
    refine disjoint_left.mpr (fun X x y => ?_)
    obtain ⟨Y,_,rfl⟩ := mem_image.mp y
    obtain ⟨l,v⟩ := n
    exact disjoint_left.mp d v (mem_powerset.mp (mem_inter.mp x).2 (mem_union_left _ v))
  have f := card_le_card (union_subset (show H ∩ V.powerset ⊆ H from inter_subset_left) u)
  rw [card_union_of_disjoint e,union_size d] at f
  exact f

theorem Split.many (h : Split C H i j) (u : 2 ≤ #C) :
    18*2^#C ≤ #H := by
  have t := (h.full u).count h.outside_nonempty
  have w := h.two_base
  have a : 4 ≤ (2:ℕ)^#C := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) u
  have b : 16*2^#C ≤ (2:ℕ)^#(board C i j) := by
    rw [h.board_size,show 2+2*#C = 2+#C+#C by omega,pow_add,pow_add]
    exact Nat.mul_le_mul_right _ (by norm_num;omega)
  omega


end Frankl.SharpRay
