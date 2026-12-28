module

public import Frankl.ListWitness

/-!
# Adding the available numbers of tests on disjoint systems
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset LocalWeights StopEvents Classes SingleFace Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {m n k l : ℕ}

/-- The index type records actual copies of tests. -/
def Fits (V : Finset α) (P : CubeFamily α) (m : ℕ) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (B : CubeFamily α) (R : β → CubeFamily α),
    Fintype.card β ≤ m ∧ P ⊆ B ∧ ListOn V B R ∧ Wins V B R

lemma Fits.more (f : Fits V P m) (e : m ≤ n) : Fits V P n := by
  obtain ⟨β,u,B,R,a,x,p,w⟩ := f
  exact ⟨β,u,B,R,a.trans e,x,p,w⟩

lemma Fits.add (f : Fits V P m) (g : Fits W Q n) (d : Disjoint V W) :
    Fits (V ∪ W) (P ∪ Q) (m+n) := by
  obtain ⟨β,u,B,R,a,x,p,w⟩ := f
  obtain ⟨γ,l,C,D,b,y,q,z⟩ := g
  refine ⟨β ⊕ γ,inferInstance,_,_,by rw [Fintype.card_sum];omega,?_,
    pair_list p q,pair_wins p q d w z⟩
  intro X h
  rcases mem_union.mp h with r|r
  · simpa using box_intro (x r) q.empty
  simpa using box_intro p.empty (y r)

theorem Fits.extension (f : Fits V P 924) (d : Disjoint V W) (e : #W = 12) :
    ∃ F ⊆ (V ∪ W).powerset, Joined F ∧ P ⊆ F ∧ ∀ j ∈ V, 2*#(F.filter (j ∈ ·)) < #F := by
  obtain ⟨β,u,B,R,a,x,p,w⟩ := f
  obtain ⟨F,k,l,g,r⟩ := twelve p w d e a
  exact ⟨F,k,l,x.trans g,r⟩

variable {ι : Type*} {I : Finset ι} {v : ι → Finset α} {b : ι → CubeFamily α}

def Cover (I : Finset ι) (v : ι → Finset α) (b : ι → CubeFamily α) (m k : ℕ) :=
  ∀ S ⊆ I, #S = m → Fits (S.biUnion v) (S.biUnion b) k

lemma Cover.more (p : Cover I v b m k) (e : k ≤ l) : Cover I v b m l :=
  fun _ u h => (p _ u h).more e

lemma Cover.add (d : (I : Set ι).PairwiseDisjoint v)
    (p : Cover I v b m k) (q : Cover I v b n l) : Cover I v b (m+n) (k+l) := by
  classical
  intro S u h
  obtain ⟨X,r,a⟩ := exists_subset_card_eq (show m ≤ #S by omega)
  have f : S \ X ⊆ S := sdiff_subset
  have g := q (S \ X) (f.trans u) (by rw [card_sdiff_of_subset r];omega)
  have y : Disjoint (X.biUnion v) ((S \ X).biUnion v) := by
    refine (disjoint_biUnion_left ..).mpr fun i hi => (disjoint_biUnion_right ..).mpr fun j hj => ?_
    exact d (u (r hi)) (u (f hj)) (fun e => (mem_sdiff.mp hj).2 (e ▸ hi))
  have w := (p X (r.trans u) a).add g y
  rwa [← union_biUnion,← union_biUnion,union_sdiff_of_subset r] at w

end Frankl.RepeatedBlocks
