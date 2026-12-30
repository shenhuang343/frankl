module

public import Frankl.NearStars

/-!
# Only one column can be private to a wing
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {p q : Fin 4} {n : ℕ}

structure Private (S : Finset α) (A P Q : CubeFamily α) (i : α) : Prop
    extends Packing S A P Q where
  wing : i ∈ used (P ∪ Q)
  sole : i ∉ shared A P Q

lemma Private.small (r : Private S A P Q i) :
    #(used A) = 5 ∧ used A ∩ used (P ∪ Q) = (used (P ∪ Q)).erase i := by
  have j : i ∉ used A := fun x => r.sole (mem_union_left _ (mem_inter.mpr ⟨x,r.wing⟩))
  have h := r.fit
  rw [used_union] at h
  have u : used A ⊆ S := subset_union_left.trans h
  have s := h (mem_union_right _ r.wing)
  have w := r.six
  have a := r.left_size
  have c := card_le_card u
  have n := card_sdiff_of_subset u
  have d : i ∈ S \ used A := mem_sdiff.mpr ⟨s,j⟩
  have z := card_pos.mpr (show (S \ used A).Nonempty from ⟨i,d⟩)
  refine ⟨by omega,?_⟩
  ext t
  rw [mem_inter,mem_erase]
  constructor
  · exact fun m => ⟨fun e => j (e ▸ m.1),m.2⟩
  rintro ⟨l,v⟩
  refine ⟨?_,v⟩
  by_contra b
  exact l (card_le_one.mp (show #(S \ used A) ≤ 1 by omega)
    _ (mem_sdiff.mpr ⟨h (mem_union_right _ v),b⟩) _ d)

lemma Private.inside (r : Private S A P Q i) (x : X ∈ A ∪ (P ∪ Q)) (w : X ⊆ used A) :
    X ∈ options (used A) (used A ∩ used (P ∪ Q)) :=
  r.few.into x w (fun _ z => r.none _ (mem_union_left _ z))

lemma Private.capacity (r : Private S A P Q i) : #A + (#P + #Q) ≤ 16 := by
  let R := used A
  let T := used (P ∪ Q)
  have v : A ∪ (P ∪ Q) ⊆ options R (R ∩ T) ∪ star T i := by
    intro X x
    by_cases h : X ⊆ R
    · exact mem_union_left _ (r.inside x h)
    have w := (mem_union.mp x).resolve_left (fun y => h (used_sub y))
    obtain ⟨j,d,m⟩ := not_subset.mp h
    have l : i ∈ X := by
      by_contra f
      have y : j ∈ T.erase i :=
        mem_erase.mpr ⟨fun e => f (e ▸ d),used_sub w d⟩
      rw [← r.small.2] at y
      exact m (mem_inter.mp y).1
    exact mem_union_right _ (star_mem (r.few.small _ x) (used_sub w) l)
  have a := (card_le_card v).trans (card_union_le ..)
  rw [card_union_of_disjoint r.disjoint,card_union_of_disjoint r.sides] at a
  have y := option_count (show R ∩ T ⊆ R from inter_subset_left)
  have n : #R = 5 := r.small.1
  have d : R ∩ T = T.erase i := r.small.2
  have p := star_count T i
  have t := card_pos.mpr (show T.Nonempty from ⟨_,r.wing⟩)
  have e : #(R ∩ T) = #T-1 := by rw [d,card_erase_of_mem r.wing]
  rw [n,e,show Nat.choose 5 2 = 10 by decide] at y
  have u := card_le_card (show T ⊆ S by
    have h := r.fit
    rw [used_union] at h
    exact subset_union_right.trans h)
  have w := r.six
  omega


end Frankl.NearOverlap
