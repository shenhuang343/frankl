module

public import Frankl.PayingBlocks

/-!
# One extra row on two disjoint pairs
-/

@[expose] public section
namespace Frankl.UniversalFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {k l : α}

lemma missing_bias (u : i ∉ U) : bias {U} i = -1 := by
  rw [bias,filter_singleton,ite_eq_right u]
  norm_num

lemma extra_closed (i j k l : α) (x : X ∈ box (binary i j) (binary k l)) :
    ({i,j} ∪ {k} : Finset α) ∪ X ∈ insert ({i,j} ∪ {k}) (box (binary i j) (binary k l)) := by
  obtain ⟨M,a,N,b,rfl⟩ := box_elim x
  have e : M ⊆ ({i,j} : Finset α) := by
    simp only [binary,mem_insert,mem_singleton] at a
    rcases a with rfl|rfl <;> simp
  have q : M ⊆ ({i,j} ∪ {k} : Finset α) := e.trans subset_union_left
  rw [← union_assoc,union_eq_left.mpr q]
  rcases mem_insert.mp b with g|g
  · simp [g]
  have u := mem_singleton.mp g
  rw [u,union_assoc,union_eq_right.mpr (singleton_subset_iff.mpr (mem_insert_self ..))]
  exact mem_insert_of_mem (box_intro (by simp [binary]) (by simp [binary]))

lemma extra_new (f : k ≠ l) (s : Disjoint ({i,j} : Finset α) {k,l}) :
    ({i,j} ∪ {k} : Finset α) ∉ box (binary i j) (binary k l) := by
  intro x
  obtain ⟨M,a,N,b,w⟩ := box_elim x
  have q : k ∉ ({i,j} : Finset α) := disjoint_left.mp s.symm (mem_insert_self ..)
  have r : l ∉ ({i,j} : Finset α) :=
    disjoint_left.mp s.symm (mem_insert_of_mem (mem_singleton_self _))
  have n : k ∉ M := by
    rcases mem_insert.mp a with o|o
    · simp [o]
    rwa [mem_singleton.mp o]
  have z : k ∈ M ∪ N := w.symm ▸ mem_union_right _ (mem_singleton_self _)
  have y := (mem_union.mp z).resolve_left n
  rcases mem_insert.mp b with t|t
  · simp [t] at y
  have v : l ∈ M ∪ N := mem_union_right _ (by rw [mem_singleton.mp t];simp)
  rw [w] at v
  exact f.symm (mem_singleton.mp ((mem_union.mp v).resolve_left r))



theorem five_rows (d : Deletable P) (m : Mate P i j) (e : i ≠ j)
    (n : Mate P k l) (f : k ≠ l) (s : Disjoint ({i,j} : Finset α) {k,l}) :
    ∃ A, Pays P ({i,j} ∪ {k,l}) A i 2 ∧ #A = 5 := by
  have a := binary_balanced d m
  have b := binary_balanced d n
  have v := a.product b s
  have z : (∅ : Finset α) ∈ box (binary i j) (binary k l) := by
    simpa using box_intro (show ∅ ∈ binary i j by simp [binary])
      (show ∅ ∈ binary k l by simp [binary])
  have u := extra_new f s
  have y : ({i,j} ∪ {k} : Finset α) ⊆ ({i,j} ∪ {k,l}) :=
    union_subset_union Subset.rfl (singleton_subset_iff.mpr (mem_insert_self ..))
  refine ⟨_,augment v z u y (fun _ x => extra_closed i j k l x) (mem_union_left _ (mem_insert_self ..)) ?_,?_⟩
  · intro r h t p
    rcases mem_union.mp h with x|x
    · rw [endpoints d m e x p,mandatory_bias (mem_union_left {k} x),
        mandatory_bias (mem_union_left {k} (pair_paired d m _ x _ p))]
      norm_num
    have g : k ∈ ({i,j} ∪ {k} : Finset α) := mem_union_right _ (mem_singleton_self _)
    have h₁ : k ≠ i := fun w => disjoint_left.mp s (mem_insert_self ..)
      (w ▸ mem_insert_self k {l})
    have h₂ : l ∉ ({i,j} : Finset α) :=
      disjoint_left.mp s.symm (mem_insert_of_mem (mem_singleton_self l))
    have h₃ : l ≠ i := fun w => h₂ (w.symm ▸ mem_insert_self ..)
    have h₄ : l ∉ ({i,j} ∪ {k} : Finset α) := fun w =>
      f.symm (mem_singleton.mp ((mem_union.mp w).resolve_left h₂))
    rcases mem_insert.mp x with t₁|t₁
    · subst r
      rw [p.unique d n,mandatory_bias g,missing_bias h₄]
      simp [unitAt,h₁,h₃]
    obtain rfl := mem_singleton.mp t₁
    rw [p.unique d n.symm,mandatory_bias g,missing_bias h₄]
    simp [unitAt,h₁,h₃]
  rw [card_insert_of_notMem u,box_card s a.fit b.fit,binary_size,binary_size]


end Frankl.UniversalFC
