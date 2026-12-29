module

public import Frankl.StrictAtoms

/-!
# Deleting rows of size one or two in balanced extensions
-/

@[expose] public section
namespace Frankl.AtomFC
open Finset LocalWeights StopEvents Classes SingleFace EqualFaces

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- The short rows can be removed from every row. -/
def Deletable (P : CubeFamily α) : Prop :=
  ∀ X ∈ P, #X ≤ 2 → ∀ Y ∈ P, Y \ X ∈ P

def covered (P : CubeFamily α) := (P.filter (fun X => #X ≤ 2)).biUnion id

def leftOver (V : Finset α) (P : CubeFamily α) := V \ covered P

lemma mem_covered : i ∈ covered P ↔ ∃ X ∈ P, #X ≤ 2 ∧ i ∈ X := by
  simp only [covered,mem_biUnion,mem_filter,id_eq]
  exact exists_congr fun _ => and_assoc

lemma covered_sub (p : P ⊆ V.powerset) : covered P ⊆ V := by
  intro i h
  obtain ⟨X,x,_,u⟩ := mem_covered.mp h
  exact mem_powerset.mp (p x) u

lemma tiny_form (a : i ∈ X) (b : #X ≤ 2) : ∃ j, X = {i,j} := by
  have u := card_erase_add_one a
  rcases (X.erase i).eq_empty_or_nonempty with m|m
  · exact ⟨i,by simpa [m] using (insert_erase a).symm⟩
  have w := card_pos.mpr m
  obtain ⟨j,e⟩ := card_eq_one.mp (show #(X.erase i) = 1 by omega)
  exact ⟨j,by rw [← e,insert_erase a]⟩

lemma small_retract (c : Joined H) (r : AtMostHalf V H) (x : X ∈ H)
    (s : X ⊆ V) (b : #X ≤ 2) (y : Y ∈ H) : Y \ X ∈ H := by
  rcases X.eq_empty_or_nonempty with d|⟨i,hi⟩
  · simpa [d] using y
  obtain ⟨j,rfl⟩ := tiny_form hi b
  have u := insert_subset_iff.mp s
  exact retract_pair c r u.1 (singleton_subset_iff.mp u.2) x y

theorem necessary_delete (c : Joined H) (r : AtMostHalf V H) :
    Deletable (H ∩ V.powerset) := by
  intro X x b Y y
  obtain ⟨g,n⟩ := mem_inter.mp x
  obtain ⟨v,w⟩ := mem_inter.mp y
  exact mem_inter.mpr ⟨small_retract c r g (mem_powerset.mp n) b v,
    mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp w))⟩

theorem necessary_rest (c : Joined H) (r : AtMostHalf V H)
    (u : P = H ∩ V.powerset) :
    ¬Certificate (leftOver V P) (P ∩ (leftOver V P).powerset) := by
  intro a
  refine forced_by_certificate inter_subset_right a
    (inter_subset_left.trans (u ▸ inter_subset_left)) c (r.mono sdiff_subset) ?_
  intro X x h n
  by_contra! k
  obtain ⟨i,b⟩ := n
  have m : X ∈ P := by
    rw [u]
    exact mem_inter.mpr ⟨x,mem_powerset.mpr (h.trans sdiff_subset)⟩
  exact (mem_sdiff.mp (h b)).2 (mem_covered.mpr ⟨X,m,by omega,b⟩)

lemma Deletable.remove (d : Deletable P) (a : A ⊆ P)
    (b : ∀ X ∈ A, #X ≤ 2) (y : Y ∈ P) : Y \ A.biUnion id ∈ P := by
  induction A using Finset.induction_on with
  | empty => simpa using y
  | @insert X A _ ih =>
    have t := ih ((subset_insert ..).trans a) (fun Z z => b Z (mem_insert_of_mem z))
    rw [biUnion_insert,id_eq,union_comm,← sdiff_sdiff_left]
    exact d _ (a (mem_insert_self ..)) (b _ (mem_insert_self ..)) _ t

lemma Deletable.project (d : Deletable P) (y : Y ∈ P) : Y \ covered P ∈ P :=
  d.remove (filter_subset ..) (fun _ x => (mem_filter.mp x).2) y

end Frankl.AtomFC
