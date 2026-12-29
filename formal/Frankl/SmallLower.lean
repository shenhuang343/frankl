module

public import Frankl.SmallMoment

/-!
# Coatoms and additional upper copies in the lower face
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D : CubeFamily α}

def credit (V : Finset α) (A D : CubeFamily α) (j : α) :=
  #(coverAt V A j) + #(coverAt V A j \ D)

structure Tall (V : Finset α) (A : CubeFamily α) : Prop where
  size : #V = 4
  fit : A ⊆ V.powerset
  high : ∀ X ∈ A, 3 ≤ #X

lemma Tall.unique (p : Tall V A) (hi : i ∈ V) (x : X ∈ A) (u : i ∉ X) :
    X = V.erase i := by
  apply eq_of_subset_of_card_le (subset_erase.mpr ⟨mem_powerset.mp (p.fit x),u⟩)
  rw [card_erase_of_mem hi,p.size]
  exact p.high X x

lemma Tall.cover (p : Tall V A) (hi : i ∈ V) :
    #A ≤ #(coverAt V A i)+1 := by
  have b : A ⊆ insert (V.erase i) (coverAt V A i) := by
    intro X x
    by_cases y : i ∈ X
    · exact mem_insert_of_mem (coverAt_sub p.fit i (mem_filter.mpr ⟨x,y⟩))
    exact mem_insert.mpr (Or.inl (p.unique hi x y))
  exact (card_le_card b).trans (card_insert_le ..)

lemma Tall.miss (p : Tall V A) (hi : i ∈ V) (x : credit V A D i < #A) :
    V.erase i ∈ A := by
  by_contra u
  have b : A ⊆ coverAt V A i := by
    intro X y
    apply coverAt_sub p.fit
    refine mem_filter.mpr ⟨y,?_⟩
    by_contra w
    exact u (p.unique hi y w ▸ y)
  have := card_le_card b
  unfold credit at x
  omega

lemma Tall.base (p : Tall V A) (D : CubeFamily α) (hi : i ∈ V) :
    #A ≤ credit V A D i + 1 := by
  unfold credit
  have := p.cover hi
  omega

lemma Tall.bonus (p : Tall V A) (hi : i ∈ V) (hj : j ∈ V) (e : i ≠ j)
    (x : V.erase i ∈ A) : 2 ≤ #(coverAt V A j) := by
  have z : V.erase i ∈ coverAt V A j :=
    coverAt_sub p.fit _ (mem_filter.mpr ⟨x,mem_erase.mpr ⟨e.symm,hj⟩⟩)
  have a : V ∈ coverAt V A j := upward (rising_cover V A j) z (erase_subset ..) Subset.rfl
  have b : V.erase i ≠ V := fun w => notMem_erase i V (w.symm ▸ hi)
  exact one_lt_card.mpr ⟨_,z,_,a,b⟩

lemma Tall.copy (p : Tall V A) (hj : j ∈ V) (e : i ≠ j) (x : V.erase i ∈ A)
    (t : mark i D = #D) : 1 ≤ #(coverAt V A j \ D) := by
  have z : V.erase i ∈ coverAt V A j :=
    coverAt_sub p.fit _ (mem_filter.mpr ⟨x,mem_erase.mpr ⟨e.symm,hj⟩⟩)
  exact card_pos.mpr ⟨_,mem_sdiff.mpr ⟨z,fun u =>
    notMem_erase i V ((common_iff D i).mp t _ u)⟩⟩

lemma Tall.other (p : Tall V A) (hj : j ∈ V) (e : i ≠ j) (x : V.erase i ∈ A)
    (t : mark i D = #D) : #A ≤ credit V A D j := by
  unfold credit
  have := p.copy hj e x t
  have := p.cover hj
  omega

lemma Tall.triple (p : Tall V A) (hi : i ∈ V) (hj : j ∈ V) (e : i ≠ j)
    (x : V.erase i ∈ A) (t : mark i D = #D) : 3 ≤ credit V A D j :=
  Nat.add_le_add (p.bonus hi hj e x) (p.copy hj e x t)

lemma Tall.one_bad (p : Tall V A) (z : #A ≤ 2) (hi : i ∈ V) (hj : j ∈ V)
    (e : i ≠ j) (x : credit V A D i < #A) : #A ≤ credit V A D j :=
  (z.trans (p.bonus hi hj e (p.miss hi x))).trans (Nat.le_add_right ..)


lemma Tall.exchange (p : Tall V A) (hi : i ∈ V) (hj : j ∈ V) (e : i ≠ j)
    (a : mark i D = #D) (b : mark j D = #D) (x : credit V A D i < #A) :
    #A + 1 ≤ credit V A D j := by
  have s := p.copy hj e (p.miss hi x) a
  refine Nat.add_le_add ?_ s
  apply card_le_card
  intro X y
  apply coverAt_sub p.fit
  refine mem_filter.mpr ⟨y,?_⟩
  by_contra w
  exact x.not_ge (p.other hi e.symm (p.unique hj y w ▸ y) b)

end Frankl.EndpointFC
