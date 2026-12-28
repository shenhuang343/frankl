module

public import Frankl.TestRotation

/-!
# Encoding an arbitrary finite list of tests at one level of the exterior cube
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset LocalWeights StopEvents Classes SingleFace Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {β : Type*} [Fintype β] {R : β → CubeFamily α} {r : ℕ}

theorem on_tags (p : ListOn V B R) (w : Wins V B R) (d : Disjoint V W)
    (h : 0 < r) (c : Fintype.card β ≤ (#W).choose r) :
    ∃ F ⊆ (V ∪ W).powerset, Joined F ∧ B ⊆ F ∧ ∀ j ∈ V, 2*#(F.filter (j ∈ ·)) < #F := by
  classical
  obtain ⟨D,G,t,k⟩ := middle_tags h (show #(univ : Finset β) ≤ (#W).choose r by rwa [card_univ])
  have z : ∀ u ∈ (univ : Finset β), R u ⊆ V.powerset := fun u _ => p.fits u
  have y : ∀ u ∈ (univ : Finset β), Stable B (R u) :=
    fun u _ => ⟨p.joins _,fun X x Y v => p.joins _ X x Y (p.sub u v)⟩
  refine ⟨_,merge_fit t p.fit z,merge_joined t p.fit p.closed z y,
    fun _ x => mem_union_left _ (mem_union_left _ x),fun j hj => ?_⟩
  have e := merge_mark t d p.fit z hj
  simp only [fun i => k i (mem_univ i),Nat.cast_one,one_mul] at e
  have f := e.trans_lt (w j hj).2
  rw [mark_eq,sub_neg] at f
  exact_mod_cast f

theorem twelve (p : ListOn V B R) (w : Wins V B R) (d : Disjoint V W)
    (s : #W = 12) (c : Fintype.card β ≤ 924) :
    ∃ F ⊆ (V ∪ W).powerset, Joined F ∧ B ⊆ F ∧ ∀ j ∈ V, 2*#(F.filter (j ∈ ·)) < #F :=
  on_tags p w d (by decide : 0 < 6) (by rw [s];exact c)

end Frankl.RepeatedBlocks
