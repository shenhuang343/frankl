module

public import Frankl.Switchable

/-!
# A single positive column and disjoint short rows
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def supportOf (C : CubeFamily α) := C.biUnion id

def board (C : CubeFamily α) (i j : α) : Finset α := {i,j} ∪ supportOf C

def intact (X U : Finset α) : Prop := Disjoint X U ∨ U ⊆ X

def separates (H : CubeFamily α) (U : Finset α) :=
  ∃ X ∈ H, ¬ intact X U

structure System (C H : CubeFamily α) (i j : α) : Prop where
  closed : Joined H
  diff : i ≠ j
  pair : ({i,j} : Finset α) ∈ H
  sub : C ⊆ H
  shape : ∀ U ∈ C, ∃ a b, U = {a,b}
  apart : ∀ U ∈ C, ∀ W ∈ C, U ≠ W → Disjoint U W
  sep : Disjoint ({i,j} : Finset α) (supportOf C)
  first : bias H i = 2^#C
  second : bias H j = 0
  tied : ∀ l ∈ supportOf C, bias H l = 0
  inside : ∀ X ∈ H, X ⊆ board C i j → ∀ U ∈ insert ({i,j} : Finset α) C, intact X U

lemma support_mem : i ∈ supportOf C ↔ ∃ U ∈ C, i ∈ U := mem_biUnion

lemma support_sub (a : A ⊆ C) : supportOf A ⊆ supportOf C := by
  intro l v
  obtain ⟨Y,y,t⟩ := support_mem.mp v
  exact support_mem.mpr ⟨Y,a y,t⟩

lemma support_in (u : U ∈ C) : U ⊆ supportOf C :=
  fun _ t => support_mem.mpr ⟨U,u,t⟩

lemma support_insert (U : Finset α) (C : CubeFamily α) :
    supportOf (insert U C) = U ∪ supportOf C := by simp [supportOf]

lemma System.nonempty (h : System C H i j) (u : U ∈ C) : U.Nonempty := by
  obtain ⟨l,k,rfl⟩ := h.shape U u
  exact ⟨l,mem_insert_self ..⟩

lemma System.move (h : System C H i j) (u : U ∈ C) : SwapBlock H U := by
  obtain ⟨l,k,rfl⟩ := h.shape U u
  apply swap_block h.closed (h.sub u)
  rw [h.tied l (support_in u (mem_insert_self ..)),
    h.tied k (support_in u (mem_insert_of_mem (mem_singleton_self _))),add_zero]

lemma System.rest_apart (h : System C H i j) (u : U ∈ C) :
    Disjoint U (supportOf (C.erase U)) := by
  refine disjoint_left.mpr (fun l v t => ?_)
  obtain ⟨W,w,e⟩ := support_mem.mp t
  exact disjoint_left.mp (h.apart U u W (mem_erase.mp w).2 (mem_erase.mp w).1.symm) v e

lemma System.has_block (h : System C H i j) : C.Nonempty := by
  by_contra n
  have x := h.first
  rw [not_nonempty_iff_eq_empty.mp n,card_empty,pow_zero] at x
  have y := h.second
  unfold bias at x y
  omega

lemma System.empty (h : System C H i j) : ∅ ∈ H := by
  obtain ⟨R,r⟩ := h.has_block
  simpa using (h.move r _ (h.sub r)).2

lemma System.remove (h : System C H i j) (u : U ∈ C) (w : ¬ separates H U) :
    System (C.erase U) (absent H U) i j := by
  have f : ∀ X ∈ H, intact X U := fun X x => by_contra fun g => w ⟨X,x,g⟩
  have b := (h.move u).parts (h.nonempty u) f
  have d := h.sep.mono_right (support_in u)
  have t := h.rest_apart u
  have v := support_sub (erase_subset U C)
  refine ⟨?_,h.diff,mem_filter.mpr ⟨h.pair,d⟩,?_,fun _ x => h.shape _ (mem_erase.mp x).2,
    fun _ x _ y => h.apart _ (mem_erase.mp x).2 _ (mem_erase.mp y).2,
    h.sep.mono_right v,?_,?_,?_,?_⟩
  · intro X x Y y
    obtain ⟨a₁,b₁⟩ := mem_filter.mp x
    obtain ⟨a₂,b₂⟩ := mem_filter.mp y
    exact mem_filter.mpr ⟨h.closed _ a₁ _ a₂,disjoint_union_left.mpr ⟨b₁,b₂⟩⟩
  · exact fun _ x => mem_filter.mpr ⟨h.sub (mem_erase.mp x).2,
      t.symm.mono_left (support_in x)⟩
  · have a := b.2 i (disjoint_left.mp d (mem_insert_self ..))
    rw [h.first,← card_erase_add_one u,pow_succ'] at a
    omega
  · have a := b.2 j (disjoint_left.mp d (mem_insert_of_mem (mem_singleton_self _)))
    rw [h.second] at a
    omega
  · intro l hl
    have a := b.2 l (disjoint_left.mp t.symm hl)
    rw [h.tied l (v hl)] at a
    omega
  intro X x s W k
  exact h.inside _ (mem_filter.mp x).1 (s.trans (union_subset_union Subset.rfl v)) _
    (mem_insert.mpr ((mem_insert.mp k).imp_right (fun g => (mem_erase.mp g).2)))


end Frankl.SharpRay
