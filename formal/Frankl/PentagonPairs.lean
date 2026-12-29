module

public import Frankl.PentagonLayers

/-!
# How many triples are forced by one, two or three pairs
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D : CubeFamily α}

def addOne (V X : Finset α) : CubeFamily α := (V \ X).image fun i => insert i X

lemma add_size (v : Spread V D) (x : X ∈ rankRows D 2) : #(addOne V X) = 3 := by
  obtain ⟨a,b⟩ := mem_filter.mp x
  have t : Set.InjOn (fun i => insert i X) ↑(V \ X) := by
    intro i hi j _ e
    change insert i X = insert j X at e
    exact (mem_insert.mp (show i ∈ insert j X by rw [← e];simp)).resolve_right (mem_sdiff.mp hi).2
  rw [addOne,card_image_of_injOn t,card_sdiff_of_subset (mem_powerset.mp (v.fit a)),v.size,b]

lemma add_mem (r : Rising V D) (x : X ∈ rankRows D 2) (y : Y ∈ addOne V X) :
    X ⊆ Y ∧ Y ∈ rankRows D 3 := by
  obtain ⟨a,b⟩ := mem_filter.mp x
  obtain ⟨i,hi,rfl⟩ := mem_image.mp y
  obtain ⟨u,t⟩ := mem_sdiff.mp hi
  exact ⟨subset_insert ..,mem_filter.mpr ⟨r _ a _ u,by rw [card_insert_of_notMem t,b]⟩⟩

lemma union_lower (x : #X = 2) (y : #Y = 2) (ne : X ≠ Y) :
    3 ≤ #(X ∪ Y) := by
  by_contra! c
  have a := eq_of_subset_of_card_le (show X ⊆ X ∪ Y from subset_union_left) (by omega)
  have b := eq_of_subset_of_card_le (show Y ⊆ X ∪ Y from subset_union_right) (by omega)
  exact ne (a.trans b.symm)

lemma few_shared (v : Spread V D) (x : X ∈ rankRows D 2)
    (p : P ⊆ rankRows D 2) (u : X ∉ P) :
    #(addOne V X ∩ P.biUnion (addOne V)) ≤ #P := by
  have t : addOne V X ∩ P.biUnion (addOne V) ⊆ P.image (fun Y => X ∪ Y) := by
    intro Z z
    obtain ⟨a,b⟩ := mem_inter.mp z
    obtain ⟨Y,y,w⟩ := mem_biUnion.mp b
    obtain ⟨e,f⟩ := add_mem v.up x a
    have g := (add_mem v.up (p y) w).1
    have k := union_lower (mem_filter.mp x).2 (mem_filter.mp (p y)).2
      (fun h => u (h.symm ▸ y))
    exact mem_image.mpr ⟨_,y,eq_of_subset_of_card_le (union_subset e g)
      (by rw [(mem_filter.mp f).2];exact k)⟩
  exact (card_le_card t).trans card_image_le

def repeats : ℕ → ℕ
  | 0 => 0
  | n+1 => repeats n + n

lemma spread_count (v : Spread V D) (p : P ⊆ rankRows D 2) :
    3*#P ≤ #(P.biUnion (addOne V)) + repeats #P := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert X P o ih =>
    obtain ⟨x,t⟩ := insert_subset_iff.mp p
    have e := card_union_add_card_inter (addOne V X) (P.biUnion (addOne V))
    rw [add_size v x] at e
    have := ih t
    have := few_shared v x t o
    rw [card_insert_of_notMem o,repeats,biUnion_insert]
    omega

theorem Spread.implied (v : Spread V D) {k : ℕ} (p : k ≤ #(rankRows D 2)) :
    3*k ≤ #(rankRows D 3) + repeats k := by
  obtain ⟨P,u,t⟩ := exists_subset_card_eq p
  have h := spread_count v u
  rw [t] at h
  refine h.trans (Nat.add_le_add_right (card_le_card ?_) _)
  exact biUnion_subset.mpr fun _ x _ y => (add_mem v.up (u x) y).2

end Frankl.EndpointFC
