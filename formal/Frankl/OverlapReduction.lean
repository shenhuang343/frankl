module

public import Frankl.OverlapInternal

/-!
# Adding the empty row and preserving both triple constraints
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks FinerFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ}

def Triples (e : Fin 4 ↪ α) (H : CubeFamily α) : Prop := left.map e ∈ H ∧ right.map e ∈ H

lemma Triples.core_in (s : Triples e H) (c : Joined H) (x : ∅ ∈ H) : rename e core ⊆ H := by
  intro X w
  obtain ⟨T,t,rfl⟩ := mem_image.mp w
  simp only [core,required,mem_insert,mem_singleton] at t
  rcases t with rfl|rfl|rfl|rfl
  · simpa using x
  · exact s.1
  · exact s.2
  rw [show (univ : Row) = left ∪ right by decide,map_union]
  exact c _ s.1 _ s.2

lemma Triples.augment (s : Triples e H) : Triples e (insert ∅ H) :=
  ⟨mem_insert_of_mem s.1,mem_insert_of_mem s.2⟩

lemma Deficit.augment (u : Deficit e H k) (x : ∅ ∉ H) :
    Deficit e (insert ∅ H) (k+1) := by
  intro t
  have d := u t
  unfold bias at d ⊢
  rw [same_count,card_insert_of_notMem x]
  omega

theorem missing (c : Joined H) (s : Triples e H) (u : Deficit e H k) (x : ∅ ∉ H) :
    136 + 55*k ≤ #H := by
  have d := empty_joined c
  have r := s.augment.core_in d (mem_insert_self ..)
  have v := u.augment x
  have w := lower d (internal d r v (by omega)) v
  rw [card_insert_of_notMem x] at w
  omega

theorem two_triples (c : Joined H) (s : Triples e H) (u : Deficit e H k) (k0 : 0 < k) :
    82 + 55*k ≤ #H := by
  by_cases x : ∅ ∈ H
  · exact lower c (internal c (s.core_in c x) u k0) u
  have z := missing c s u x
  omega

lemma one_deficit (h : ∀ t, 2*#(H.filter (e t ∈ ·)) < #H) : Deficit e H 1 := by
  intro t
  have y := h t
  unfold bias
  omega

theorem below137 (c : Joined H) (s : Triples e H) (d : #H < 137) :
    ∃ t, #H ≤ 2*#(H.filter (e t ∈ ·)) := by
  by_contra! v
  have u := two_triples c s (one_deficit v) (by decide)
  omega

theorem below191 (c : Joined H) (s : Triples e H) (x : ∅ ∉ H) (d : #H < 191) :
    ∃ t, #H ≤ 2*#(H.filter (e t ∈ ·)) := by
  by_contra! v
  have u := missing c s (one_deficit v) x
  omega


end Frankl.TwoTriples
