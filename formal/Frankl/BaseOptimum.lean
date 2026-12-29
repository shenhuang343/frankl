module

public import Frankl.ExactInternal

/-!
# The lower bound with an exact prescribed product
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 6 ↪ α}

lemma separate_aux (d : Disjoint (points e) (supportOf C)) :
    Disjoint (nextPair e) (supportOf C) := by
  rw [labels_all] at d
  exact (disjoint_union_left.mp (disjoint_union_left.mp d).1).2

lemma extra_aux (d : Disjoint (points e) (supportOf C)) : nextPair e ∉ C :=
  fun k => disjoint_left.mp (separate_aux d) (mem_insert_self ..)
    (support_in k (mem_insert_self ..))

lemma separate_first (d : Disjoint (points e) (supportOf C)) :
    Disjoint (firstPair e) (supportOf (auxiliary e C)) := by
  rw [labels_all] at d
  rw [auxiliary,support_insert]
  exact disjoint_union_right.mpr ⟨block_sep e,
    (disjoint_union_left.mp (disjoint_union_left.mp d).1).1⟩

lemma aux_blocks (d : Disjoint (points e) (supportOf C)) (p : Blocks C) :
    Blocks (auxiliary e C) :=
  p.add (separate_aux d) ⟨e 2,mem_insert_self ..⟩

lemma base_blocks (d : Disjoint (points e) (supportOf C)) (p : Blocks C) :
    Blocks (insert (firstPair e) (auxiliary e C)) :=
  (aux_blocks d p).add (separate_first d) ⟨e 0,mem_insert_self ..⟩

lemma aux_count (d : Disjoint (points e) (supportOf C)) : #(auxiliary e C) = #C+1 :=
  card_insert_of_notMem (extra_aux d)

lemma base_size (d : Disjoint (points e) (supportOf C)) (p : Blocks C) :
    #(baseUnion e C) = 4*2^#C := by
  have n : firstPair e ∉ auxiliary e C := fun k =>
    disjoint_left.mp (separate_first d) (mem_insert_self ..) (support_in k (mem_insert_self ..))
  rw [baseUnion,(base_blocks d p).size,card_insert_of_notMem n,aux_count d,pow_succ',pow_succ']
  ring



def ExactRay (e : Fin 6 ↪ α) (C H : CubeFamily α) :=
  LocalWeights.Joined H ∧
  H ∩ (board (auxiliary e C) (e 0) (e 1)).powerset = baseUnion e C ∧
  bias H (e 0) = 2^(#C+1) ∧ bias H (e 1) = 0 ∧
  ∀ l ∈ supportOf (auxiliary e C), bias H l = 0

theorem ExactRay.system (s : ExactRay e C H) (d : Disjoint (points e) (supportOf C))
    (p : Blocks C) (t : ∀ U ∈ C, ∃ a b, U = {a,b}) :
    System (auxiliary e C) H (e 0) (e 1) := by
  obtain ⟨c,g,x,y,k⟩ := s
  have a := aux_blocks d p
  have f : baseUnion e C ⊆ H := g ▸ inter_subset_left
  refine ⟨c,e.injective.ne (by decide),f (all_base (mem_insert_self ..)),
    fun _ z => f (all_base (mem_insert_of_mem z)),?_,a.apart,separate_first d,
    by rwa [aux_count d],y,k,?_⟩
  · intro U u
    rcases mem_insert.mp u with v|v
    · exact ⟨_,_,v⟩
    exact t U v
  intro X u w R r
  exact (base_blocks d p).intact (show X ∈ baseUnion e C from
    g ▸ mem_inter.mpr ⟨u,mem_powerset.mpr w⟩) r

theorem ExactRay.lower (s : ExactRay e C H) (d : Disjoint (points e) (supportOf C))
    (p : Blocks C) (t : ∀ U ∈ C, ∃ a b, U = {a,b}) :
    9*#(baseUnion e C) ≤ #H := by
  have v := (s.system d p t).bound
  rw [aux_count d,pow_succ'] at v
  rw [base_size d p]
  omega


end Frankl.SharpRay
