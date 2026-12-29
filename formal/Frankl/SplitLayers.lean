module

public import Frankl.MiddleLayer

/-!
# Recovering the two proper nonempty traces in the equality case
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


abbrev roof (K : CubeFamily α) (i j : α) :=
  layerAt {i,j} (outside K {i,j})

structure TwoTraces (K A B : CubeFamily α) (i j : α) (Y Z : Finset α) : Prop where
  disjointY : Disjoint Y {i,j}
  disjointZ : Disjoint Z {i,j}
  atY : B \ roof K i j = {Y,Y ∪ {i,j}}
  atZ : A \ roof K i j = {insert i Z,Z ∪ {i,j}}
  full : middle K B i j = layerAt {i,j} Z

lemma Pieces.traces (p : Pieces K A B i j) (h : NoInnerSplit K i j)
    (v : #K + #B = 18) : ∃ Y Z, TwoTraces K A B i j Y Z := by
  obtain ⟨b,k⟩ := p.rigidity v
  have m : #(middle K B i j) = 4 := by have := p.mid_card;omega
  have t : #(A \ roof K i j) = 2 := by
    rw [card_sdiff_of_subset p.fourA,p.equal,b,layer_pair_size p.ne]
  have l : #(B \ roof K i j) = 2 := by
    rw [card_sdiff_of_subset p.fourB,b,layer_pair_size p.ne]
  have u : ({i,j} : Finset α).Nonempty := ⟨i,mem_insert_self ..⟩
  have d := outside_disjoint K ({i,j} : Finset α)
  have w := p.secondSwap.sdiff d
  obtain ⟨Y,dy,ey⟩ := binary_form w u l
  have a₁ : bias A i = bias (A \ roof K i j) i := by
    rw [bias_sub p.fourA,layer_zero d (mem_insert_self ..),zero_add]
  have j' : j ∈ ({i,j} : Finset α) := mem_insert_of_mem (mem_singleton_self _)
  have a₂ : bias A j = bias (A \ roof K i j) j := by
    rw [bias_sub p.fourA,layer_zero d j',zero_add]
  have x := p.gap
  rw [a₁,a₂] at x
  obtain ⟨X,s,r⟩ := size_two_shape t x (cut_down p.addA d)
  have y : X ∈ A \ roof K i j := by rw [r];exact mem_insert_self ..
  obtain ⟨x₁,x₂⟩ := mem_sdiff.mp y
  have o : X ∉ B := fun g => s (w.intact_at_two u l (mem_sdiff.mpr ⟨g,x₂⟩))
  have f := only_layer (p.mid_toggle h) m p.ne s (p.include_three x₁ o)
  have z : bias B j = 0 := by
    rw [bias_sub p.fourB,layer_zero d j',w.two u l j',zero_add]
  have n := p.zero
  rw [p.mid_bias,f,layer_zero disjoint_sdiff.symm j',z,a₂,r] at n
  have q := left_only s (by omega)
  exact ⟨Y,X \ {i,j},dy,disjoint_sdiff.symm,ey,by
    rw [r,← q,sdiff_union_self_eq_union],f⟩



lemma TwoTraces.lower (t : TwoTraces K A B i j Y Z) :
    Y ∈ B \ roof K i j ∧ Z ∪ {i,j} ∈ A \ roof K i j := by
  rw [t.atY,t.atZ]
  exact ⟨mem_insert_self ..,mem_insert_of_mem (mem_singleton_self _)⟩

lemma TwoTraces.union (t : TwoTraces K A B i j Y Z) (p : Pieces K A B i j) :
    Y ∪ Z = outside K {i,j} := by
  have b := (mem_sdiff.mp t.lower.1).1
  have a := (mem_sdiff.mp t.lower.2).1
  have r := p.stable.2 _ a _ (p.large b)
  have s := p.other.2 _ b _ (p.small a)
  rw [union_comm] at r
  have e : Y ∪ (Z ∪ {i,j}) ∈ roof K i j := by
    by_contra n
    have v := mem_sdiff.mpr ⟨r,n⟩
    rw [t.atZ] at v
    have w : Y ∪ (Z ∪ {i,j}) ∈ middle K B i j := by
      rw [t.full,layer_at t.disjointZ]
      rcases mem_insert.mp v with q|q
      · rw [q,insert_sdiff_of_mem _ (mem_insert_self ..),sdiff_eq_self_of_disjoint t.disjointZ]
      rw [mem_singleton.mp q,union_sdiff_distrib,sdiff_eq_self_of_disjoint t.disjointZ,
        sdiff_self,sup_bot_eq]
    exact (mem_sdiff.mp (mem_sdiff.mp w).1).2 s
  have k := (layer_at (outside_disjoint ..)).mp e
  rwa [union_sdiff_distrib,union_sdiff_distrib,sdiff_eq_self_of_disjoint t.disjointY,
    sdiff_eq_self_of_disjoint t.disjointZ,sdiff_self,sup_bot_eq] at k

lemma TwoTraces.incomparable (t : TwoTraces K A B i j Y Z) (p : Pieces K A B i j) :
    ¬ Y ⊆ Z ∧ ¬ Z ⊆ Y := by
  constructor
  · intro v
    apply (mem_sdiff.mp t.lower.2).2
    rw [roof,layer_at (outside_disjoint ..),← t.union p,union_eq_right.mpr v,
      union_sdiff_distrib,sdiff_eq_self_of_disjoint t.disjointZ,sdiff_self,sup_bot_eq]
  intro v
  apply (mem_sdiff.mp t.lower.1).2
  rw [roof,layer_at (outside_disjoint ..),← t.union p,union_eq_left.mpr v,
    sdiff_eq_self_of_disjoint t.disjointY]


end Frankl.SharpRay
