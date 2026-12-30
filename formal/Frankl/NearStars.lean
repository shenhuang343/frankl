module

public import Frankl.NearPairs

/-!
# Counting pairs through one distinguished column
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {p q : Fin 4} {n : ℕ}

def star (U : Finset α) (i : α) := U.image fun j => ({i,j} : Finset α)

lemma star_count (U : Finset α) (i : α) : #(star U i) ≤ #U := card_image_le

lemma star_mem (l : #X ≤ 2) (d : X ⊆ U) (v : i ∈ X) : X ∈ star U i := by
  have w := card_pos.mpr (show X.Nonempty from ⟨i,v⟩)
  rcases (show #X=1 ∨ #X=2 by omega) with h|h
  · obtain ⟨j,rfl⟩ := card_eq_one.mp h
    rw [mem_singleton] at v
    subst j
    exact mem_image.mpr ⟨i,singleton_subset_iff.mp d,by simp⟩
  obtain ⟨j,k,_,rfl⟩ := card_eq_two.mp h
  simp only [mem_insert,mem_singleton] at v
  rcases v with rfl|rfl
  · exact mem_image.mpr ⟨k,d (by simp),rfl⟩
  exact mem_image.mpr ⟨j,d (by simp),pair_comm ..⟩

def shared (A P Q : CubeFamily α) :=
  (used A ∩ used (P ∪ Q)) ∪ (used P ∩ used Q)

structure Packing (S : Finset α) (A P Q : CubeFamily α) : Prop where
  six : #S ≤ 6
  fit : used (A ∪ (P ∪ Q)) ⊆ S
  few : Few (A ∪ (P ∪ Q))
  many : 11 ≤ #A
  wings : 4 ≤ #P + #Q
  core : 3 + 2*(#P + #Q) ≤ #A
  balanced : #A ≤ 12 → #P=2 ∧ #Q=2
  disjoint : Disjoint A (P ∪ Q)
  sides : Disjoint P Q
  none : ∀ i ∈ shared A P Q, {i} ∉ A ∪ (P ∪ Q)

omit [DecidableEq α] in
lemma Few.restrict (a : Few A) (v : C ⊆ A) : Few C :=
  ⟨fun _ x => a.live _ (v x),fun _ x => a.small _ (v x)⟩

lemma Packing.wings_size (r : Packing S A P Q) : 4 ≤ #(P ∪ Q) := by
  rw [card_union_of_disjoint r.sides]
  exact r.wings

lemma Packing.left_size (r : Packing S A P Q) : 5 ≤ #(used A) :=
  (r.few.restrict subset_union_left).many r.many

lemma Packing.big (r : Packing S A P Q) (h : #(shared A P Q) ≤ 3) :
    ¬used (P ∪ Q) ⊆ shared A P Q := by
  intro f
  have v : P ∪ Q ⊆ (shared A P Q).powersetCard 2 := fun _ x =>
    r.few.two (mem_union_right _ x) ((used_sub x).trans f) r.none
  have w := card_le_card v
  rw [card_powersetCard] at w
  have t := Nat.choose_le_choose 2 h
  rw [show Nat.choose 3 2 = 3 by decide] at t
  have g := r.wings_size
  omega


end Frankl.NearOverlap
