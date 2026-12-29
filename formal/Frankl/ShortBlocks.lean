module

public import Frankl.ShortRows

/-!
# Singletons and disjoint pairs in the set covered by short rows
-/

@[expose] public section
namespace Frankl.AtomFC
open Finset LocalWeights StopEvents Classes SingleFace EqualFaces

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def Mate (P : CubeFamily α) (i j : α) : Prop :=
  ({i,j} : Finset α) ∈ P ∧ (i = j ∨ ({i} : Finset α) ∉ P ∧ ({j} : Finset α) ∉ P)

lemma Mate.symm (a : Mate P i j) : Mate P j i := by
  unfold Mate at *
  rw [pair_comm,eq_comm]
  tauto

lemma two_le (i j : α) : #({i,j} : Finset α) ≤ 2 :=
  (card_insert_le ..).trans (by simp)

lemma Mate.first (a : Mate P i j) : i ∈ covered P :=
  mem_covered.mpr ⟨_,a.1,two_le ..,mem_insert_self ..⟩

lemma Deletable.choose_mate (d : Deletable P) (a : i ∈ covered P) :
    ∃ j ∈ covered P, Mate P i j := by
  by_cases e : ({i} : Finset α) ∈ P
  · exact ⟨i,a,by simpa using e,Or.inl rfl⟩
  obtain ⟨X,x,b,v⟩ := mem_covered.mp a
  obtain ⟨j,rfl⟩ := tiny_form v b
  have u : i ≠ j := by rintro rfl; exact e (by simpa using x)
  refine ⟨j,mem_covered.mpr ⟨_,x,b,mem_insert_of_mem (mem_singleton_self j)⟩,x,
    Or.inr ⟨e,fun z => ?_⟩⟩
  have f : ({i,j} : Finset α) \ {j} = {i} := by
    ext k
    simp only [mem_sdiff,mem_insert,mem_singleton]
    grind
  exact e (f ▸ d _ z (by simp) _ x)

lemma Mate.short (m : Mate P i j) (d : Deletable P) (x : X ∈ P) (a : #X ≤ 2)
    (u : i ∈ X) : j ∈ X := by
  by_contra n
  have f : ({i,j} : Finset α) \ X = {j} := by
    ext k
    simp only [mem_sdiff,mem_insert,mem_singleton]
    grind
  exact m.2.elim (fun z => n (z ▸ u)) (fun b => b.2 (f ▸ d X x a _ m.1))

lemma Mate.unique {k : α} (m : Mate P i j) (d : Deletable P) (n : Mate P i k) : j = k := by
  rcases mem_insert.mp (m.short d n.1 (two_le ..) (mem_insert_self ..)) with b|b
  · subst j
    exact n.2.resolve_right (fun w => w.1 (by simpa using m.1))
  exact mem_singleton.mp b

lemma Mate.implication (m : Mate P i j) (d : Deletable P) (y : Y ∈ P)
    (a : Y ⊆ covered P) (u : i ∈ Y) : j ∈ Y := by
  by_contra n
  have b : i ≠ j := fun e => n (e ▸ u)
  let A := P.filter (fun X => #X ≤ 2 ∧ i ∉ X)
  have g : Y \ A.biUnion id = {i} := by
    ext k
    rw [mem_sdiff,mem_singleton]
    constructor
    · rintro ⟨r,h⟩
      obtain ⟨X,x,c,t⟩ := mem_covered.mp (a r)
      have z : i ∈ X := by
        by_contra v
        exact h (mem_biUnion.mpr ⟨X,mem_filter.mpr ⟨x,c,v⟩,t⟩)
      have p : ({i,j} : Finset α) ⊆ X :=
        insert_subset_iff.mpr ⟨z,singleton_subset_iff.mpr (m.short d x c z)⟩
      have w := eq_of_subset_of_card_le p (c.trans_eq (card_pair b).symm)
      rw [← w] at t
      exact (mem_insert.mp t).resolve_right (fun l => n (mem_singleton.mp l ▸ r))
    rintro rfl
    refine ⟨u,fun h => ?_⟩
    obtain ⟨X,x,z⟩ := mem_biUnion.mp h
    exact (mem_filter.mp x).2.2 z
  have v := d.remove (show A ⊆ P from filter_subset ..) (fun _ x => (mem_filter.mp x).2.1) y
  exact (m.2.resolve_left b).1 (g ▸ v)


def occurs (P : CubeFamily α) (i : α) := #(P.filter (i ∈ ·))

lemma pair_total (c : Joined P) (d : Deletable P) (v : ({i,j} : Finset α) ∈ P) :
    occurs P i + occurs P j = #P := by
  let B : Finset α := {i,j}
  let L := P \ (DenseFC.col P i ∪ DenseFC.col P j)
  let R := DenseFC.col P i ∩ DenseFC.col P j
  have s : DenseFC.col P i ∪ DenseFC.col P j ⊆ P := union_subset (filter_subset ..) (filter_subset ..)
  have eq (Y) (y : Y ∈ L) : (Y ∪ B) \ B = Y := by
    have e := mem_sdiff.mp y
    have u : i ∉ Y := fun m => e.2 (mem_union_left _ (mem_filter.mpr ⟨e.1,m⟩))
    have w : j ∉ Y := fun m => e.2 (mem_union_right _ (mem_filter.mpr ⟨e.1,m⟩))
    ext k
    simp only [B,mem_sdiff,mem_union,mem_insert,mem_singleton]
    grind
  have b : L.image (· ∪ B) = R := by
    ext Y
    constructor
    · intro y
      obtain ⟨Z,z,rfl⟩ := mem_image.mp y
      have g := c _ (mem_sdiff.mp z).1 _ v
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨g,mem_union_right _ (mem_insert_self ..)⟩,
        mem_filter.mpr ⟨g,mem_union_right _ (mem_insert_of_mem (mem_singleton_self j))⟩⟩
    intro y
    obtain ⟨h,g⟩ := mem_inter.mp y
    have u := mem_filter.mp h
    have w := (mem_filter.mp g).2
    have a : B ⊆ Y := insert_subset_iff.mpr ⟨u.2,singleton_subset_iff.mpr w⟩
    refine mem_image.mpr ⟨Y \ B,mem_sdiff.mpr ⟨d B v (two_le ..) Y u.1,?_⟩,
      sdiff_union_of_subset a⟩
    intro l
    rcases mem_union.mp l with t|t
    · exact (mem_sdiff.mp (mem_filter.mp t).2).2 (mem_insert_self ..)
    exact (mem_sdiff.mp (mem_filter.mp t).2).2 (mem_insert_of_mem (mem_singleton_self j))
  have n : #R = #L := by
    rw [← b]
    refine card_image_of_injOn ?_
    intro Y y Z z e
    exact (eq _ y).symm.trans ((congrArg (· \ B) e).trans (eq _ z))
  have t := card_union_add_card_inter (DenseFC.col P i) (DenseFC.col P j)
  have a := card_sdiff_add_card_eq_card s
  change #(DenseFC.col P i) + #(DenseFC.col P j) = #P
  unfold L R at n
  omega

lemma Mate.balance (m : Mate P i j) (c : Joined P) (d : Deletable P) :
    mark i P = (occurs P i:ℝ) - occurs P j := by
  rw [mark_eq,← pair_total c d m.1,Nat.cast_add,occurs,occurs]
  ring

end Frankl.AtomFC
