module

public import Frankl.WholeChoices

/-!
# The size and projections of a collection of split pairs
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


structure Split (C H : CubeFamily α) (i j : α) : Prop extends System C H i j where
  all : ∀ U ∈ C, separates H U

lemma Split.endpoints (h : Split C H i j) (u : U ∈ C) :
    ∃ a b, U = {a,b} ∧ a ≠ b ∧ (Mixed H a b).Nonempty ∧ (Mixed H b a).Nonempty := by
  obtain ⟨a,b,rfl⟩ := h.shape U u
  have v := h.tied _ (support_in u (mem_insert_self ..))
  have w := h.tied _ (support_in u (mem_insert_of_mem (mem_singleton_self b)))
  have m : (Mixed H a b).Nonempty := by
    obtain ⟨X,x,y⟩ := h.all _ u
    by_contra n
    exact y (no_split (not_nonempty_iff_eq_empty.mp n) (v.trans w.symm) x)
  have t : a ≠ b := by
    rintro rfl
    obtain ⟨X,x⟩ := m
    obtain ⟨_,s,z⟩ := mixed_member.mp x
    exact z s
  exact ⟨a,b,rfl,t,m,mixed_pos (v.trans w.symm) m⟩

lemma Split.size (h : Split C H i j) (a : A ⊆ C) : #(supportOf A) = 2*#A := by
  induction A using Finset.induction_on with
  | empty => simp [supportOf]
  | @insert U A u ih =>
    obtain ⟨f,b⟩ := insert_subset_iff.mp a
    obtain ⟨p,q,rfl,e,_⟩ := h.endpoints f
    have d := (h.rest_apart f).mono_right
      (support_sub (show A ⊆ C.erase {p,q} from fun _ x =>
        mem_erase.mpr ⟨by rintro rfl;exact u x,b x⟩))
    rw [support_insert,card_union_of_disjoint d,card_pair e,ih b,card_insert_of_notMem u]
    omega

lemma Split.board_size (h : Split C H i j) : #(board C i j) = 2 + 2*#C := by
  rw [board,card_union_of_disjoint h.sep,card_pair h.diff,h.size Subset.rfl]

lemma Split.witness (h : Split C H i j) (u : U ∈ C) {l : α} (v : l ∈ U) :
    ∃ X ∈ H, X ∩ U = {l} := by
  obtain ⟨a,b,rfl,e,⟨X,x⟩,⟨Y,y⟩⟩ := h.endpoints u
  obtain ⟨g,p,q⟩ := mixed_member.mp x
  obtain ⟨f,r,s⟩ := mixed_member.mp y
  rcases mem_insert.mp v with t|t
  · exact ⟨X,g,by ext k;simp only [mem_inter,mem_insert,mem_singleton];grind⟩
  exact ⟨Y,f,by have := mem_singleton.mp t;ext k;simp only [mem_inter,mem_insert,mem_singleton];grind⟩

lemma System.preserve_one (h : System C H i j) (u : U ∈ C) (x : X ∈ H)
    (y : Y ∈ H) (g : X \ supportOf C ⊆ Y) : Y ∪ (X ∩ U) ∈ H := by
  have e : Y ∪ (X \ supportOf (C.erase U)) = Y ∪ (X ∩ U) := by
    have d := h.rest_apart u
    have r := support_insert U (C.erase U)
    rw [insert_erase u] at r
    rw [r] at g
    ext l
    have t : l ∈ U → l ∉ supportOf (C.erase U) := fun v => disjoint_left.mp d v
    have w : l ∈ X \ (U ∪ supportOf (C.erase U)) → l ∈ Y := fun v => g v
    simp only [mem_union,mem_sdiff,mem_inter] at w ⊢
    tauto
  exact e ▸ h.closed Y y _ (h.subtract (erase_subset U C) x)


end Frankl.SharpRay
