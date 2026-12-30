module

public import Frankl.OverlapNumbers

/-!
# Joins between distinct groups and closure within one group
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ}

lemma choices.empty (v : choices B) : ∅ ∈ B := by
  rcases v with rfl|rfl|rfl <;> decide

lemma choices.separate (a : choices B) (b : choices L) (v : B ⊆ L) : B = L := by
  revert v
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;> decide

lemma group_live (v : X ∈ group e H Z B) : X ≠ Z ∧ X ≠ ∅ ∧ X ∈ tags e H :=
  mem_others.mp (mem_group.mp v).1

lemma group_eq (v : X ∈ group e H Z B) : part e H X = B := (mem_group.mp v).2

lemma Pattern.kind (r : Pattern e H Z) (v : X ∈ group e H Z B) : choices B :=
  group_eq v ▸ r.shape _ (mem_group.mp v).1

lemma Pattern.push (r : Pattern e H Z) (c : Joined H)
    (x : X ∈ group e H Z B) (y : Y ∈ group e H Z L) :
    X ∪ Y = Z ∨ X ∪ Y ∈ group e H Z B := by
  by_cases h : X ∪ Y = Z
  · exact .inl h
  have v : ∅ ∈ part e H Y := by rw [group_eq y]; exact (r.kind y).empty
  have g : B ⊆ part e H (X ∪ Y) := by
    intro T t
    have w : T ∈ part e H X := by rwa [group_eq x]
    simpa only [union_empty] using part_join c w v
  have u : X ∪ Y ≠ ∅ := fun d => (group_live x).2.1 (union_eq_empty.mp d).1
  have d := mem_others.mpr ⟨h,u,active_part.mpr ⟨_,g (r.kind x).empty⟩⟩
  exact .inr (mem_group.mpr ⟨d,((r.kind x).separate (r.shape _ d) g).symm⟩)

theorem Pattern.cross (r : Pattern e H Z) (c : Joined H)
    (x : X ∈ group e H Z B) (y : Y ∈ group e H Z L) (d : B ≠ L) : X ∪ Y = Z := by
  rcases r.push c x y with v|v
  · exact v
  have w := r.push c y x
  rw [union_comm] at w
  have z := w.resolve_left (group_live v).1
  exact (d ((group_eq v).symm.trans (group_eq z))).elim

theorem Pattern.within (r : Pattern e H Z) (c : Joined H)
    (x : X ∈ group e H Z B) (y : Y ∈ group e H Z B) :
    X ∪ Y = Z ∨ X ∪ Y ∈ group e H Z B :=
  r.push c x y


end Frankl.TwoTriples
