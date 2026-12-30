module

public import Frankl.NearShared

/-!
# The two-triple restriction forces every negative tag to have size at least four
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {p q : Fin 4} {n : ℕ}

def OnlyTwo (e : Fin 4 ↪ α) (H : CubeFamily α) :=
  H.filter (fun X => #X = 3) = {left.map e,right.map e}

lemma OnlyTwo.inside (r : OnlyTwo e H) (x : X ∈ H) (v : #X=3) : X ⊆ points e := by
  have z : X ∈ H.filter (fun Y => #Y = 3) := mem_filter.mpr ⟨x,v⟩
  rw [r,mem_insert,mem_singleton] at z
  rcases z with rfl|rfl <;> exact map_fit ..

lemma OnlyTwo.forbid (r : OnlyTwo e H) (x : X ∈ tags e H) (n : X ≠ ∅)
    (v : T ∈ part e H X) : #X + #T ≠ 3 := by
  intro s
  have d := tag_disjoint x
  have a : #(X ∪ T.map e) = 3 := by
    rw [card_union_of_disjoint (d.mono_right (map_fit ..)),card_map,s]
  have u := r.inside (from_part v) a
  obtain ⟨i,h⟩ := ne_empty_iff_nonempty.mp n
  exact disjoint_left.mp d h (u (mem_union_left _ h))

lemma OnlyTwo.large (r : OnlyTwo e H) (x : X ∈ tags e H) (n : X ≠ ∅)
    (b : choices B) (s : B ⊆ part e H X) : 4 ≤ #X := by
  have l : ∃ T ∈ B, #T = 1 := by rcases b with rfl|rfl|rfl <;> decide
  have j : ∃ T ∈ B, #T = 2 := by rcases b with rfl|rfl|rfl <;> decide
  obtain ⟨T,t,h⟩ := l
  obtain ⟨D,d,a⟩ := j
  have u := r.forbid x n (s b.empty)
  have v := r.forbid x n (s t)
  have w := r.forbid x n (s d)
  have f := card_pos.mpr (ne_empty_iff_nonempty.mp n)
  rw [card_empty] at u
  omega

def needed (e : Fin 4 ↪ α) (H : CubeFamily α) (Z : Finset α) :=
  negative e H Z ∪ (group e H Z wingL ∪ group e H Z wingR)

lemma Problem.section (r : Problem e H k Z) (v : X ∈ needed e H Z) :
    X ∈ others e H Z ∧ (∃ B, choices B ∧ B ⊆ part e H X) ∧ part e H X ≠ cube := by
  rcases mem_union.mp v with x|y
  · obtain ⟨a,b⟩ := mem_negative.mp x
    exact ⟨a,⟨middle,.inl rfl,(central_deficit (r.stable X) b).2.1⟩,
      fun h => by rw [h,all_rows.2.1] at b;omega⟩
  rcases mem_union.mp y with l|l
  · refine ⟨(mem_group.mp l).1,⟨wingL,.inr (.inl rfl),(group_eq l).symm.subset⟩,?_⟩
    rw [group_eq l]
    decide
  refine ⟨(mem_group.mp l).1,⟨wingR,.inr (.inr rfl),(group_eq l).symm.subset⟩,?_⟩
  rw [group_eq l]
  decide

lemma Problem.width (r : Problem e H k Z) (h : OnlyTwo e H) (v : X ∈ needed e H Z) :
    4 ≤ #X := by
  obtain ⟨x,⟨_,b,s⟩,_⟩ := r.section v
  obtain ⟨_,n,t⟩ := mem_others.mp x
  exact h.large t n b s


end Frankl.NearOverlap
