module

public import Frankl.Prefix

/-!
# The first column of smallest shadow

If membership in column i implies membership in column j, then the
shadow of the rows missing j sits inside the shadow of those missing i
after deleting the ignored coordinate on each side. Hence among
distinct columns a first column of smallest shadow forces no other
column. Its singleton is a row as soon as the column occurs.
-/

@[expose] public section
namespace Frankl
open Finset

variable {α : Type*} [DecidableEq α] {D : CubeFamily α}
variable {I y : Finset α} {i j : α}

def zeroFace (I : Finset α) (D : CubeFamily α) (i : α) :=
  cylinder (I \ {i}) D ∅ {i} i

theorem mem_zeroFace :
    y ∈ zeroFace I D i ↔ y ⊆ I ∧ i ∉ y ∧ ∃ X ∈ D, i ∉ X ∧ y ⊆ X := by
  rw [zeroFace,mem_cylinder]
  constructor
  · rintro ⟨s,X,hX,_,m,u⟩
    have miss : i ∉ y := fun h => (mem_sdiff.mp (s h)).2 (mem_singleton_self i)
    refine ⟨s.trans sdiff_subset,miss,X,hX,m,?_⟩
    intro w hw
    rcases mem_union.mp (u hw) with a|b
    · exact a
    exact (miss (mem_singleton.mp b ▸ hw)).elim
  · rintro ⟨s,m,X,hX,a,b⟩
    refine ⟨?_,X,hX,empty_subset _,a,b.trans subset_union_left⟩
    intro w hw
    exact mem_sdiff.mpr ⟨s hw,fun e => m (mem_singleton.mp e ▸ hw)⟩

theorem implies_back (iv : i ∈ I) (jv : j ∈ I)
    (least : #(cylinder I D ∅ {i} i) ≤ #(cylinder I D ∅ {j} j))
    (h : ∀ X ∈ D, i ∈ X → j ∈ X) :
    ∀ X ∈ D, j ∈ X → i ∈ X := by
  have incl : zeroFace I D j ⊆ zeroFace I D i := by
    intro z hz
    obtain ⟨s,_,X,hX,m,u⟩ := mem_zeroFace.mp hz
    have no : i ∉ X := fun e => m (h X hX e)
    exact mem_zeroFace.mpr ⟨s,fun e => no (u e),X,hX,no,u⟩
  have eq : zeroFace I D j = zeroFace I D i := by
    apply eq_of_subset_of_card_le incl
    rw [cylinder_size I D ∅ i (singleton_subset_iff.mpr iv),
        cylinder_size I D ∅ j (singleton_subset_iff.mpr jv),
        card_singleton,card_singleton] at least
    unfold zeroFace
    omega
  intro X hX has
  by_contra neg
  have a : {j} ∈ zeroFace I D i := mem_zeroFace.mpr
    ⟨singleton_subset_iff.mpr jv,fun e => neg ((singleton_subset_iff.mpr has) e),
      X,hX,neg,singleton_subset_iff.mpr has⟩
  rw [← eq] at a
  exact (mem_zeroFace.mp a).2.1 (mem_singleton_self j)

theorem selected_singleton (h : Closed D) (box : ∀ X ∈ D, X ⊆ I)
    (sep : ∀ i ∈ I, ∀ j ∈ I, (∀ X ∈ D, i ∈ X ↔ j ∈ X) → i = j)
    (hit : ∃ X ∈ D, i ∈ X)
    (least : ∀ j ∈ I, #(cylinder I D ∅ {i} i) ≤ #(cylinder I D ∅ {j} j)) :
    ({i} : Finset α) ∈ D := by
  obtain ⟨X,hX,hi⟩ := hit
  have iv := box X hX hi
  obtain ⟨Z,hZ,p⟩ := h.gen_exists ⟨X,hX,singleton_subset_iff.mpr hi⟩
  obtain ⟨s,u⟩ := mem_gens.mp p
  suffices Z = {i} by rwa [← this]
  refine Subset.antisymm ?_ s
  intro j hj
  have jv := box Z hZ hj
  have imp : ∀ Y ∈ D, i ∈ Y → j ∈ Y :=
    fun Y hy v => u Y hy (singleton_subset_iff.mpr v) hj
  exact mem_singleton.mpr (sep i iv j jv (fun Y hy =>
    ⟨imp Y hy,implies_back iv jv (least j jv) imp Y hy⟩)).symm

end Frankl
