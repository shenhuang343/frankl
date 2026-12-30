module

public import Frankl.OverlapCells

/-!
# Counting the two opposite states of a pair
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {B L : Cells} {T Z : Row} {p q : Fin 4}

lemma pair_disjoint (t : T ∈ low p q) : Disjoint T ({p,q} : Row) := by
  rw [disjoint_insert_right,disjoint_singleton_right]
  exact low_iff.mp t

lemma push_inj (B : Cells) (p q : Fin 4) :
    Set.InjOn (fun X => X ∪ ({p,q} : Row)) ↑(B ∩ low p q) := by
  have t (X) (x : X ∈ B ∩ low p q) : (X ∪ {p,q}) \ {p,q} = X := by
    rw [union_sdiff_right,sdiff_eq_self_of_disjoint (pair_disjoint (mem_inter.mp x).2)]
  intro X x Y y e
  exact (t _ x).symm.trans ((congrArg (· \ ({p,q} : Row)) e).trans (t _ y))

def pushed (B : Cells) (p q : Fin 4) := (B ∩ low p q).image (fun X => X ∪ ({p,q} : Row))

lemma push_card (B : Cells) (p q : Fin 4) : #(pushed B p q) = #(B ∩ low p q) :=
  card_image_of_injOn (push_inj B p q)

lemma push_sub (u : ∀ X ∈ B ∩ low p q, X ∪ {p,q} ∈ B) :
    pushed B p q ⊆ B ∩ high p q := by
  intro X x
  obtain ⟨Z,z,rfl⟩ := mem_image.mp x
  exact mem_inter.mpr ⟨u Z z,high_iff.mpr (by simp)⟩

lemma gap_nonnegative (u : ∀ X ∈ B ∩ low p q, X ∪ {p,q} ∈ B) :
    0 ≤ gap B p q := by
  have a := card_le_card (push_sub u)
  rw [push_card] at a
  unfold gap
  omega

lemma left_free : low 0 1 = {∅,{2},{3},ends} := by decide
lemma right_free : low 2 3 = {∅,{0},{1},spine} := by decide
lemma above_left : high 0 1 = insert spine required := by decide
lemma required_three : #required = 3 := by decide
lemma low_four : #(low 0 1)=4 ∧ #(low 2 3)=4 := by decide
lemma full_four : #(high 0 1)=4 := by decide

lemma without_spine (b : Stable core B) (h : B ∩ low 2 3 = ∅) : 0 ≤ centre B := by
  apply gap_nonnegative
  intro X x
  obtain ⟨u,v⟩ := mem_inter.mp x
  rw [left_free] at v
  simp only [mem_insert,mem_singleton] at v
  rcases v with rfl|rfl|rfl|rfl
  · exact (notMem_empty _ (h ▸ (mem_inter.mpr ⟨u,by decide⟩ :
      (∅ : Row) ∈ B ∩ low 2 3))).elim
  · rw [show ({2} : Row) ∪ {0,1} = {2} ∪ left by decide]
    exact b.2 _ u _ (by decide)
  · rw [show ({3} : Row) ∪ {0,1} = {3} ∪ right by decide]
    exact b.2 _ u _ (by decide)
  rw [show ends ∪ ({0,1}:Row) = ends ∪ left by decide]
  exact b.2 _ u _ (by decide)

lemma force_required (b : Stable core B) (h : (B ∩ low 2 3).Nonempty) :
    required ⊆ B := by
  obtain ⟨X,x⟩ := h
  obtain ⟨u,v⟩ := mem_inter.mp x
  rw [right_free] at v
  have w : X ⊆ spine := (show ({∅,{0},{1},spine} : Cells) ⊆ spine.powerset by decide)
    v |> mem_powerset.mp
  intro Y y
  have z : spine ⊆ Y := (show ∀ Y ∈ required, spine ⊆ Y by decide) Y y
  have s := b.2 _ u _ (mem_insert_of_mem y)
  rwa [union_eq_right.mpr (w.trans z)] at s

end Frankl.TwoTriples
