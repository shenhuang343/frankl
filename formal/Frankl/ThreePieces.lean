module

public import Frankl.StableSlacks

/-!
# The two split projections and the projection omitting both auxiliary columns
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {a b l : α}

structure Pieces (K A B : CubeFamily α) (i j : α) : Prop where
  ne : i ≠ j
  closed : Joined K
  empty : ∅ ∈ K
  pair : ({i,j} : Finset α) ∈ K
  stable : Stable K A
  other : Stable K B
  small : A ⊆ K
  large : B ⊆ K
  extA : ∀ X ∈ A, ¬ X ⊆ ({i,j} : Finset α)
  extB : ∀ X ∈ B, ¬ X ⊆ ({i,j} : Finset α)
  left : (Mixed K i j).Nonempty
  right : (Mixed K j i).Nonempty
  equal : #A = #B
  coreSwap : SwapBlock K {i,j}
  secondSwap : SwapBlock B {i,j}
  gap : bias A i + bias A j = 2
  zero : 2*bias K j + (bias A j + bias B j) = 0

lemma absent_closed (c : Joined H) (U : Finset α) : Joined (absent H U) := by
  intro X x Y y
  obtain ⟨l,g⟩ := mem_filter.mp x
  obtain ⟨r,k⟩ := mem_filter.mp y
  exact mem_filter.mpr ⟨c _ l _ r,disjoint_union_left.mpr ⟨g,k⟩⟩

lemma through_pair (t : SwapBlock H U) (d : Disjoint ({i,j} : Finset α) U)
    (v : (Mixed H i j).Nonempty) : (Mixed (absent H U) i j).Nonempty := by
  obtain ⟨X,x⟩ := v
  obtain ⟨p,q,r⟩ := mixed_member.mp x
  exact ⟨_,mixed_member.mpr ⟨t.disjoint p,mem_sdiff.mpr
    ⟨q,disjoint_left.mp d (mem_insert_self ..)⟩,fun w => r (mem_sdiff.mp w).1⟩⟩

lemma singleton_support (U : Finset α) : supportOf {U} = U := by simp [supportOf]

lemma out_of_base (h : System {({a,b} : Finset α)} H i j)
    (x : X ∈ side H a b) : ¬ X ⊆ ({i,j} : Finset α) := by
  obtain ⟨Y,y,rfl⟩ := mem_image.mp x
  obtain ⟨u,v,w⟩ := mixed_member.mp y
  intro s
  have t : Y ⊆ board {({a,b} : Finset α)} i j := by
    rw [board,singleton_support]
    intro l k
    by_cases p : l ∈ ({a,b} : Finset α)
    · exact mem_union_right _ p
    exact mem_union_left _ (s (mem_sdiff.mpr ⟨k,p⟩))
  rcases h.inside _ u t {a,b} (mem_insert_of_mem (mem_singleton_self _)) with d|d
  · exact disjoint_left.mp d v (mem_insert_self ..)
  exact w (d (mem_insert_of_mem (mem_singleton_self _)))



theorem System.exact_pieces (h : System {({a,b} : Finset α)} H i j) :
    ∃ u v, ({a,b} : Finset α) = {u,v} ∧
      Pieces (absent H {a,b}) (side H u v) (side H v u) i j ∧
      #H = 2*(#(absent H {a,b})+#(side H v u)) := by
  have w := h.move (mem_singleton_self _)
  have t := w
  rw [pair_comm a b] at t
  have f := side_sub w
  have g := side_sub t
  have x := side_stable h.closed w
  have y := side_stable h.closed t
  have d := h.sep
  rw [singleton_support] at d
  have c := absent_closed h.closed ({a,b} : Finset α)
  have u : ({i,j} : Finset α) ∈ absent H {a,b} := mem_filter.mpr ⟨h.pair,d⟩
  have e : ∅ ∈ absent H {a,b} := mem_filter.mpr ⟨h.empty,disjoint_empty_left _⟩
  have l := through_pair w d h.two_splits.1
  have d' := d
  rw [pair_comm i j] at d'
  have r := through_pair w d' h.two_splits.2
  have z : #(side H a b) = #(side H b a) := by
    rw [side_size,side_size]
    apply mixed_equal
    rw [h.tied a (by simp [singleton_support]),h.tied b (by simp [singleton_support])]
  have k := (partition_bias w (disjoint_left.mp d (mem_insert_self ..))).symm
  have m := (partition_bias w (disjoint_left.mp d' (mem_insert_self ..))).symm
  rw [h.first,card_singleton,pow_one] at k
  rw [h.second] at m
  have j' := h
  rw [pair_comm a b] at j'
  have p : ∀ X ∈ side H a b, ¬ X ⊆ ({i,j} : Finset α) := fun _ o => out_of_base h o
  have q : ∀ X ∈ side H b a, ¬ X ⊆ ({i,j} : Finset α) := fun _ o => out_of_base j' o
  have count := partition_size w
  rw [pair_comm b a] at g y
  obtain ⟨s,v|v⟩ := three_slacks (fun X a₁ => c X a₁ _ u)
    (fun X a₁ => x.2 X a₁ _ u) (fun X a₁ => y.2 X a₁ _ u) k m
  · exact ⟨a,b,rfl,⟨h.diff,c,e,u,x,y,f,g,p,q,l,r,z,s,v.2,v.1,m⟩,by omega⟩
  exact ⟨b,a,pair_comm ..,⟨h.diff,c,e,u,y,x,g,f,q,p,l,r,z.symm,s,v.2,v.1,by rwa [add_comm
    (bias (side H b a) j) (bias (side H a b) j)]⟩,by omega⟩


theorem System.pieces (h : System {({a,b} : Finset α)} H i j) :
    ∃ K A B, Pieces K A B i j ∧ #H = 2*(#K+#B) := by
  obtain ⟨_,_,_,p,u⟩ := h.exact_pieces
  exact ⟨_,_,_,p,u⟩

end Frankl.SharpRay
