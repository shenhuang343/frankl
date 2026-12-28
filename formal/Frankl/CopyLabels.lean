module

public import Frankl.TestMatrix

/-!
# Realizing a prescribed number of copies with shared extra labels
-/

@[expose] public section
namespace Frankl.SmallExtension
open Finset LocalWeights StopEvents Classes SingleFace Restricted EdgeStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma increasing_count (W : Finset α) {c : ℕ} (b : c ≤ 2^#W) :
    ∃ D : CubeFamily α, D ⊆ W.powerset ∧ Rising W D ∧ #D = c := by
  induction c with
  | zero => exact ⟨∅,empty_subset _,by simp [Rising],rfl⟩
  | succ c ih =>
    obtain ⟨D,a,r,t⟩ := ih (by omega)
    have l : ¬W.powerset ⊆ D := by
      intro h
      have z := card_le_card h
      rw [card_powerset,t] at z
      omega
    obtain ⟨Z,f,m⟩ := not_subset.mp l
    obtain ⟨X,x,h⟩ := exists_max_image (W.powerset \ D) card
      ⟨Z,mem_sdiff.mpr ⟨f,m⟩⟩
    obtain ⟨u,v⟩ := mem_sdiff.mp x
    refine ⟨insert X D,insert_subset u a,?_,by rw [card_insert_of_notMem v,t]⟩
    intro Y y j hj
    rcases mem_insert.mp y with e|g
    · subst Y
      by_cases w : j ∈ X
      · rw [insert_eq_of_mem w]
        exact mem_insert_self ..
      refine mem_insert_of_mem ?_
      by_contra g
      have p := h (insert j X)
        (mem_sdiff.mpr ⟨mem_powerset.mpr (insert_subset hj (mem_powerset.mp u)),g⟩)
      rw [card_insert_of_notMem w] at p
      omega
    exact mem_insert_of_mem (r _ g _ hj)

lemma copy_count (W : Finset α) {c : ℕ} (b : c ≤ 2^#W) :
    ∃ D : CubeFamily α, D ⊆ W.powerset ∧ Joined D ∧ #D = c := by
  obtain ⟨D,h,r,t⟩ := increasing_count W b
  exact ⟨D,h,fun _ x _ y => upward r x subset_union_left
    (union_subset (mem_powerset.mp (h x)) (mem_powerset.mp (h y))),t⟩

lemma copy_stable (a : A ⊆ B) (c : Joined B) (k : Joined C) :
    Stable A (box B C) := by
  refine ⟨box_closed c k,fun Z z U u => ?_⟩
  obtain ⟨X,x,Y,y,rfl⟩ := box_elim z
  rw [union_right_comm]
  exact box_intro (c _ x _ (a u)) y

end Frankl.SmallExtension
