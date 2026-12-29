module

public import Frankl.QuarterShapes

/-!
# Two disjoint pairs or two distinct triples on the residual four marks
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma EndFamily.fourCount (t : EndFamily V H) (n : #V = 4) :
    #(H ∩ V.powerset) = 4 := by
  have z := t.count (by omega)
  rw [n] at z
  omega

lemma EndFamily.done (t : EndFamily V H) (n : #V = 4) (x : X ∈ H) (y : Y ∈ H)
    (p : X ≠ ∅) (q : Y ≠ ∅) (a : X ≠ V) (b : Y ≠ V) (e : X ≠ Y) (j : X ∪ Y=V) :
    H ∩ V.powerset = {∅,X,Y,V} := by
  have s : X ⊆ V := by rw [← j];exact subset_union_left
  have u : Y ⊆ V := by rw [← j];exact subset_union_right
  have d : V ∈ H := by rw [← j];exact t.closed _ x _ y
  have f : ∅ ≠ V := by intro r;rw [← r,card_empty] at n;omega
  have g : {∅,X,Y,V} ⊆ H ∩ V.powerset := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨t.zero,⟨mem_inter.mpr ⟨x,mem_powerset.mpr s⟩,
      mem_inter.mpr ⟨y,mem_powerset.mpr u⟩,mem_inter.mpr ⟨d,mem_powerset.mpr Subset.rfl⟩⟩⟩
  refine (eq_of_subset_of_card_le g ?_).symm
  rw [t.fourCount n,card_insert_of_notMem (by simp [f,p.symm,q.symm] :
    ∅ ∉ ({X,Y,V} : CubeFamily α)),card_insert_of_notMem (by simp [a,e] :
    X ∉ ({Y,V} : CubeFamily α)),card_pair b]

lemma EndFamily.pairs (t : EndFamily V H) (n : #V = 4)
    (s : X ⊆ V) (x : X ∈ H) (p : #X = 2) : Residual V (H ∩ V.powerset) := by
  have y : V \ X ∈ H := by
    rcases QuarterFC.pair_limit t.enough t.closed t.low t.none s x p with f|⟨_,f⟩
    · omega
    exact f
  have q : #(V \ X) = 2 := by rw [card_sdiff_of_subset s,n,p]
  have a : X ≠ ∅ := by intro e;rw [e,card_empty] at p;omega
  have b : V \ X ≠ ∅ := by intro e;rw [e,card_empty] at q;omega
  have c : X ≠ V := by intro e;rw [e] at p;omega
  have d : V \ X ≠ V := by intro e;rw [e] at q;omega
  have j : X ∪ (V \ X) = V := union_sdiff_of_subset s
  have k : X ≠ V \ X := fun r => c (by simpa only [← r,union_self] using j)
  exact Or.inr (Or.inr (Or.inl ⟨n,X,s,p,t.done n x y a b c d k j⟩))

lemma EndFamily.triples (t : EndFamily V H) (n : #V = 4)
    (no : ¬ ∃ X ⊆ V, X ∈ H ∧ #X=2) : Residual V (H ∩ V.powerset) := by
  let B := (H ∩ V.powerset).erase ∅
  have k : #B = 3 := by unfold B;rw [card_erase_of_mem t.zero,t.fourCount n]
  have m : 1 < #(B.erase V) := by
    by_cases h : V ∈ B
    · rw [card_erase_of_mem h,k];decide
    rw [erase_eq_of_notMem h,k];decide
  have aux (Z) (z : Z ∈ B.erase V) : Z ≠ V ∧ Z ≠ ∅ ∧ Z ∈ H ∧ Z ⊆ V ∧ #Z=3 := by
    obtain ⟨a,b⟩ := mem_erase.mp z
    obtain ⟨c,d⟩ := mem_erase.mp b
    obtain ⟨x,w⟩ := mem_inter.mp d
    have u := mem_powerset.mp w
    have l := large_row t.none x u c
    have v : #Z ≠ 2 := fun h => no ⟨_,u,x,h⟩
    have h : #Z < #V := lt_of_not_ge fun y => a (eq_of_subset_of_card_le u y)
    exact ⟨a,c,x,u,by omega⟩
  obtain ⟨X,x,Y,y,e⟩ := one_lt_card.mp m
  obtain ⟨a,p,b,s,u⟩ := aux X x
  obtain ⟨d,q,f,w,v⟩ := aux Y y
  have j : X ∪ Y = V := by
    refine eq_of_subset_of_card_le (union_subset s w) ?_
    by_contra! h
    exact e ((eq_of_subset_of_card_le (show X ⊆ X ∪ Y from subset_union_left)
      (by omega)).trans (eq_of_subset_of_card_le subset_union_right (by omega)).symm)
  exact Or.inr (Or.inr (Or.inr ⟨n,X,s,Y,w,u,v,e,t.done n b f p q a d e j⟩))

end Frankl.EndpointFC
