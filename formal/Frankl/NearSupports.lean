module

public import Frankl.NearMeets

/-!
# Counting distinct nonempty complements on disjoint supports
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {p q : Fin 4} {n : ℕ}

def missed (Z : Finset α) (A : CubeFamily α) := A.biUnion (fun X => Z \ X)

lemma within (Z : Finset α) (A : CubeFamily α) : missed Z A ⊆ Z := by
  intro i h
  obtain ⟨_,_,v⟩ := mem_biUnion.mp h
  exact (mem_sdiff.mp v).1

lemma supports (h : Meet Z A C) : Disjoint (missed Z A) (missed Z C) := by
  refine disjoint_left.mpr fun i v w => ?_
  obtain ⟨X,x,p⟩ := mem_biUnion.mp v
  obtain ⟨Y,y,q⟩ := mem_biUnion.mp w
  obtain ⟨j,u⟩ := mem_sdiff.mp p
  rw [← h _ x _ y] at j
  exact (mem_sdiff.mp q).2 ((mem_union.mp j).resolve_left u)

lemma support_bound (a : Z ∉ A) (c : C.Nonempty) (h : Meet Z A C) :
    Nat.clog 2 (#A+1) ≤ #(missed Z A) := by
  obtain ⟨Y,y⟩ := c
  have x (X) (v : X ∈ A) : X ⊆ Z := subset_union_left.trans (h X v Y y).subset
  let M := A.image (fun R => Z \ R)
  have t : ∅ ∉ M := by
    intro b
    obtain ⟨R,r,f⟩ := mem_image.mp b
    exact a ((Subset.antisymm (x _ r) (sdiff_eq_empty_iff_subset.mp f)) ▸ r)
  have w : insert ∅ M ⊆ (missed Z A).powerset := by
    refine insert_subset (mem_powerset.mpr (empty_subset _)) ?_
    intro T v
    obtain ⟨R,r,rfl⟩ := mem_image.mp v
    exact mem_powerset.mpr (fun _ z => mem_biUnion.mpr ⟨R,r,z⟩)
  have s : #M = #A := by
    apply card_image_of_injOn
    intro D d L l e
    simpa only [Finset.sdiff_sdiff_eq_self (x D d),Finset.sdiff_sdiff_eq_self (x L l)]
      using congrArg (fun R => Z \ R) e
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  simpa only [card_insert_of_notMem t,s,card_powerset] using card_le_card w

lemma triple_bound (a : Z ∉ A) (p : Z ∉ P) (q : Z ∉ Q)
    (u : A.Nonempty) (v : P.Nonempty) (x : Meet Z A P) (y : Meet Z A Q) (z : Meet Z P Q) :
    Nat.clog 2 (#A+1) + Nat.clog 2 (#P+1) + Nat.clog 2 (#Q+1) ≤ #Z := by
  have j := card_le_card (union_subset (union_subset (within Z A) (within Z P)) (within Z Q))
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨supports y,supports z⟩),
    card_union_of_disjoint (supports x)] at j
  exact le_trans (Nat.add_le_add (Nat.add_le_add (support_bound a v x)
    (support_bound p u x.symm)) (support_bound q u y.symm)) j


end Frankl.NearOverlap
