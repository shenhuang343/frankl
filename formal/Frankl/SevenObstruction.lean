module

public import Frankl.UnionDensity
public import Frankl.TraceFC
public import Frankl.SixBlocks

/-!
# An explicit seven-column system and its enlargements
-/

@[expose] public section
namespace Frankl.FinerFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- Both final columns and a five-bit integer between 5 and 31. -/
def exampleRows : CubeFamily ℕ :=
  {{1,3,6,7},{2,3,6,7},{1,2,3,6,7},
   {4,6,7},{1,4,6,7},{2,4,6,7},
   {1,2,4,6,7},{3,4,6,7},{1,3,4,6,7},
   {2,3,4,6,7},{1,2,3,4,6,7},{5,6,7},
   {1,5,6,7},{2,5,6,7},{1,2,5,6,7},
   {3,5,6,7},{1,3,5,6,7},{2,3,5,6,7},
   {1,2,3,5,6,7},{4,5,6,7},{1,4,5,6,7},
   {2,4,5,6,7},{1,2,4,5,6,7},{3,4,5,6,7},
   {1,3,4,5,6,7},{2,3,4,5,6,7},{1,2,3,4,5,6,7}}

def testWeight : ℕ → ℕ
  | 1 | 2 => 66
  | 3 | 4 | 5 => 69
  | _ => 103

lemma example_size : #exampleRows = 27 ∧ seven ∈ exampleRows ∧ ∅ ∉ exampleRows ∧
    exampleRows ⊆ seven.powerset := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma negative : ∀ i ∈ seven, netScore seven exampleRows testWeight i < 0 := by decide +kernel

theorem example_fails : ¬ FC seven exampleRows :=
  strict_negative ⟨1,by decide⟩ example_size.2.2.2 testWeight (by decide) negative


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
lemma base_closed : Joined exampleRows := by
  have s : Rising seven exampleRows := by
    unfold Rising
    decide +kernel
  intro X x Y y
  exact upward s x subset_union_left (union_subset (mem_powerset.mp (example_size.2.2.2 x))
    (mem_powerset.mp (example_size.2.2.2 y)))

lemma zero_insert (f : ¬ FC V P) :
    ¬ FC V (insert ∅ P) := by
  intro g
  refine f fun H c b => ?_
  obtain ⟨j,x,k⟩ := g (insert ∅ H) (empty_joined c) (insert_subset_insert _ b)
  rw [same_count] at k
  exact ⟨j,x,(card_le_card (subset_insert ..)).trans k⟩

theorem enlarge [Infinite α] (v : V.Nonempty) (p : P ⊆ V.powerset) (e : ∅ ∉ P)
    (f : ¬ FC V P) (d : Disjoint V W) :
    ¬ FC (V ∪ W) (insert ∅ (box P W.powerset)) ∧
    #(insert ∅ (box P W.powerset)) = #P * 2^#W + 1 := by
  have b : ∅ ∉ box P W.powerset := by
    intro x
    obtain ⟨Y,y,Z,_,h⟩ := box_elim x
    exact e ((union_eq_empty.mp h).1 ▸ y)
  refine ⟨zero_insert (fun h => f (hitting d v p e Subset.rfl h)),?_⟩
  rw [card_insert_of_notMem b,box_card d p Subset.rfl,card_powerset]

theorem all_sizes (k : ℕ) :
    ∃ (V : Finset ℕ) (P : CubeFamily ℕ), #V = 7+k ∧ #P = 27*2^k+1 ∧
      P ⊆ V.powerset ∧ V ∈ P ∧ ∅ ∈ P ∧ Joined P ∧ ¬ FC V P := by
  let W := range (k+8) \ range 8
  have c : #W = k := by
    rw [show W = range (k+8) \ range 8 from rfl,
      card_sdiff_of_subset (range_mono (by omega)),card_range,card_range]
    omega
  have d : Disjoint seven W := by
    have s : seven ⊆ range 8 := by decide
    exact disjoint_left.mpr fun i a b => (mem_sdiff.mp b).2 (s a)
  obtain ⟨z,t,e,p⟩ := example_size
  obtain ⟨f,g⟩ := enlarge ⟨1,by decide⟩ p e example_fails d
  have w := box_fit (W:=W) p Subset.rfl
  refine ⟨seven ∪ W,insert ∅ (box exampleRows W.powerset),?_,?_,?_,?_,mem_insert_self ..,
    empty_joined (box_closed base_closed (cube_joined W)),f⟩
  · rw [card_union_of_disjoint d,c,show #seven = 7 by decide]
  · rwa [z,c] at g
  · exact insert_subset_iff.mpr ⟨mem_powerset.mpr (empty_subset _),w⟩
  exact mem_insert_of_mem (box_intro t (mem_powerset.mpr Subset.rfl))

end Frankl.FinerFC
