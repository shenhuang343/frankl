module

public import Frankl.NearPrivate

/-!
# Four shared columns are necessary on six exterior points
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {p q : Fin 4} {n : ℕ}

lemma Private.no_avoid (r : Private S A P Q i) (w : C ⊆ P ∪ Q) (n : #C = 2) :
    i ∈ used C := by
  by_contra h
  let J := used A ∩ used (P ∪ Q)
  have g (X) (x : X ∈ C) : X ⊆ J := by
    unfold J
    rw [r.small.2]
    exact fun j y => mem_erase.mpr ⟨fun e => h (e ▸ used_sub x y),used_sub (w x) y⟩
  have t : C ⊆ J.powersetCard 2 := fun _ x =>
    r.few.two (mem_union_right _ (w x)) (g _ x) fun _ v => r.none _ (mem_union_left _ v)
  have v := card_le_card t
  rw [n,card_powersetCard] at v
  have l : 3 ≤ #J := by
    by_contra! a
    have u := Nat.choose_le_choose 2 (show #J ≤ 2 by omega)
    rw [show Nat.choose 2 2 = 1 by decide] at u
    omega
  have f : A ∪ C ⊆ options (used A) J := by
    intro X x
    rcases mem_union.mp x with h|h
    · exact r.inside (mem_union_left _ h) (used_sub h)
    exact r.inside (mem_union_right _ (w h)) ((g _ h).trans inter_subset_left)
  have a := (card_le_card f).trans (option_count (show J ⊆ used A from inter_subset_left))
  rw [card_union_of_disjoint (r.disjoint.mono_right w),n,r.small.1,
    show Nat.choose 5 2 = 10 by decide] at a
  have b := r.many
  omega

theorem Packing.four (r : Packing S A P Q) : 4 ≤ #(shared A P Q) := by
  by_contra! h
  obtain ⟨i,w,x⟩ := not_subset.mp (r.big (by omega))
  have p : Private S A P Q i := ⟨r,w,x⟩
  have y := p.capacity
  have f := r.wings
  obtain ⟨a,b⟩ := r.balanced (by omega)
  exact x (mem_union_right _ (mem_inter.mpr
    ⟨p.no_avoid subset_union_left a,p.no_avoid subset_union_right b⟩))


end Frankl.NearOverlap
